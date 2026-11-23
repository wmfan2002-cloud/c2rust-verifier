"""Compatibility facade for the bounded official DeepSeek client. Offline by default."""

from __future__ import annotations

import json
import os
import ssl
import urllib.request
from dataclasses import dataclass, field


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
    _client: object = field(default=None,repr=False,compare=False)


class LLMError(RuntimeError):
    pass


def complete(messages: list[dict], config: LLMConfig, json_mode: bool = True) -> dict:
    from .deepseek import Client, Limits, DeepSeekError
    if config.base_url.rstrip('/') != 'https://api.deepseek.com':
        raise LLMError('Only the official DeepSeek endpoint is enabled')
    get_client(config)
    try:
        if json_mode:
            return config._client.json(messages,model=config.model,effort=config.reasoning_effort,task=config.task,stream=config.stream)
        message=config._client.chat(messages,model=config.model,effort=config.reasoning_effort,task=config.task,stream=config.stream,json_mode=False)
        return {'text':message.get('content','')}
    except DeepSeekError as exc:raise LLMError(str(exc)) from None


def get_client(config):
    from .deepseek import Client, Limits
    if config._client is None:
        config._client=Client(config.api_key,authorized=config.source_authorized,report_path=config.usage_path,
            limits=Limits(max_requests=config.max_requests,retries=config.retries,
                concurrency=config.concurrency,max_tokens=config.max_tokens,
                timeout=config.timeout,budget_usd=config.budget_usd))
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
