"""Minimal chat-completions client with no third-party dependency.

This targets DeepSeek's `/chat/completions` endpoint, so the same client also
works with any provider that exposes that API. The API key is read from the
environment; it is never written to disk by
this module.
"""

from __future__ import annotations

import json
import os
import ssl
import urllib.request
from dataclasses import dataclass, field


@dataclass
class LLMConfig:
    base_url: str = "https://api.deepseek.com"
    model: str = "deepseek-chat"
    api_key: str = field(default_factory=lambda: os.environ.get("DEEPSEEK_API_KEY", ""), repr=False)
    temperature: float = 0.0
    max_tokens: int = 4096
    timeout: int = 120


class LLMError(RuntimeError):
    pass


def complete(messages: list[dict], config: LLMConfig, json_mode: bool = True) -> dict:
    if not config.api_key:
        raise LLMError("No API key configured in the selected environment.")
    url = config.base_url.rstrip("/") + "/chat/completions"
    payload = {
        "model": config.model,
        "messages": messages,
        "temperature": config.temperature,
        "max_tokens": config.max_tokens,
        "stream": False,
    }
    if json_mode:
        payload["response_format"] = {"type": "json_object"}
    body = json.dumps(payload).encode("utf-8")
    request = urllib.request.Request(
        url,
        data=body,
        method="POST",
        headers={
            "Content-Type": "application/json",
            "Authorization": f"Bearer {config.api_key}",
        },
    )
    try:
        with urllib.request.urlopen(request, timeout=config.timeout, context=_ssl_context()) as resp:
            data = json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as exc:
        raise LLMError(f"LLM HTTP {exc.code}") from None
    except urllib.error.URLError as exc:
        raise LLMError(f"LLM network error: {exc.reason}") from exc
    try:
        content = data["choices"][0]["message"]["content"]
    except (KeyError, IndexError) as exc:
        raise LLMError("Unexpected LLM response shape") from None
    if json_mode:
        content = content.strip()
        if content.startswith("```"):
            content = content.strip("`")
            if content.lower().startswith("json"):
                content = content[4:]
        try:
            return json.loads(content)
        except json.JSONDecodeError as exc:
            raise LLMError("LLM returned invalid JSON") from None
    return {"text": content}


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
