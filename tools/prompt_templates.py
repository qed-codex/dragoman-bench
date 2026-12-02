"""Versioned benchmark messages, including their terminating newline."""

import hashlib
from pathlib import Path

DIRECTORY = Path(__file__).resolve().parents[1] / "prompts"
NAMES = ("informalize", "reformalize", "account_repair")


def load_templates():
    return {name: (DIRECTORY / (name + ".txt")).read_bytes().decode("utf-8") for name in NAMES}


def template_hashes(templates):
    return {name: hashlib.sha256(text.encode("utf-8")).hexdigest() for name, text in templates.items()}
