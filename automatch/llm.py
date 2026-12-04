"""Compatibility facade for the bounded OpenAI-compatible DeepSeek client. Offline by default."""

from __future__ import annotations

import os
import ssl
import threading
from dataclasses import dataclass, field

_CLIENT_LOCK = threading.Lock()


@dataclass
class LLMConfig:
    base_url: str = "https://api.deepseek.com"
    model: str = "auto"
    api_key: str = field(default_factory=lambda: os.environ.get("DEEPSEEK_API_KEY", ""), repr=False)
    temperature: float = 0.0
    max_tokens: int = 4096
    timeout: int = 120
    source_authorized: bool = False
    reasoning_effort: str = 'high'
    task: str = 'matching'
    max_requests: int = 12
    retries: int = 2
    concurrency: int = 2
    budget_usd: float = 0.0
    stream: bool = False
    usage_path: str | None = None
    cache_dir: str | None = None
    enable_cache: bool | None = None
    _client: object = field(default=None, repr=False, compare=False)


class LLMError(RuntimeError):
    pass


def config_from_env(
    *,
    api_key_env: str = "DEEPSEEK_API_KEY",
    base_url: str | None = None,
    model: str | None = None,
    source_authorized: bool = False,
    budget_usd: float = 0.0,
    max_requests: int = 12,
    max_tokens: int = 4096,
    timeout: int = 120,
    usage_path: str | None = None,
    cache_dir: str | None = None,
) -> LLMConfig:
    """Build an LLMConfig from explicit arguments and environment variables without hardcoding secrets."""
    from .process_env import register
    register(api_key_env)
    resolved_url = base_url or os.environ.get("DEEPSEEK_BASE_URL") or "https://api.deepseek.com"
    resolved_model = model or os.environ.get("DEEPSEEK_MODEL") or "auto"
    key = os.environ.get(api_key_env, "")
    return LLMConfig(
        base_url=resolved_url,
        model=resolved_model,
        api_key=key,
        source_authorized=source_authorized,
        budget_usd=budget_usd,
        max_requests=max_requests,
        max_tokens=max_tokens,
        timeout=timeout,
        usage_path=usage_path,
        cache_dir=cache_dir,
    )


def complete(messages: list[dict], config: LLMConfig, json_mode: bool = True) -> dict:
    from .deepseek import DeepSeekError
    if not str(config.base_url or '').startswith('https://'):
        raise LLMError('Model endpoint requires HTTPS')
    client = get_client(config)
    try:
        if json_mode:
            return client.json(
                messages,
                model=config.model,
                effort=config.reasoning_effort,
                task=config.task,
                stream=config.stream,
            )
        message = client.chat(
            messages,
            model=config.model,
            effort=config.reasoning_effort,
            task=config.task,
            stream=config.stream,
            json_mode=False,
        )
        return {'text': message.get('content', '')}
    except DeepSeekError as exc:
        raise LLMError(str(exc)) from None


def get_client(config: LLMConfig):
    from .deepseek import Client, Limits, DeepSeekError
    with _CLIENT_LOCK:
        if config._client is None:
            try:
                config._client = Client(
                    config.api_key,
                    base_url=config.base_url,
                    authorized=config.source_authorized,
                    report_path=config.usage_path,
                    cache_dir=config.cache_dir,
                    enable_cache=config.enable_cache,
                    limits=Limits(
                        max_requests=config.max_requests,
                        retries=config.retries,
                        concurrency=config.concurrency,
                        max_tokens=config.max_tokens,
                        timeout=config.timeout,
                        budget_usd=config.budget_usd,
                    ),
                )
            except DeepSeekError as exc:
                raise LLMError(str(exc)) from None
        return config._client


def _ssl_context() -> ssl.SSLContext:
    """Pick a CA bundle the host actually has. Python installs on macOS
    sometimes ship without one, while the OS keeps certificates at
    /etc/ssl/cert.pem."""
    candidates = [
        os.environ.get("SSL_CERT_FILE"),
        "/etc/ssl/cert.pem",
        "/etc/pki/tls/certs/ca-bundle.crt",
        "/usr/local/etc/openssl/cert.pem",
    ]
    for path in candidates:
        if path and os.path.isfile(path):
            return ssl.create_default_context(cafile=path)
    try:
        import certifi  # type: ignore
        return ssl.create_default_context(cafile=certifi.where())
    except ImportError:
        return ssl.create_default_context()
