#!/usr/bin/env python3
"""Read this skill's local preferences without changing files or device state."""

import json
from pathlib import Path
import sys


def load_config(path):
    with path.open(encoding="utf-8") as source:
        config = json.load(source)

    if not isinstance(config, dict):
        raise ValueError("Configuration must be a JSON object.")

    required = {"host_id", "host_label", "max_leases_per_session"}
    if set(config) != required:
        raise ValueError(
            "Use exactly host_id, host_label and max_leases_per_session; "
            "see config.example.json."
        )

    for key in ("host_id", "host_label"):
        value = config[key]
        if value is not None and (not isinstance(value, str) or not value.strip()):
            raise ValueError(f"{key} must be null or a non-empty string.")

    limit = config["max_leases_per_session"]
    if type(limit) is not int or limit < 1:
        raise ValueError("max_leases_per_session must be a positive integer.")

    return config


def main():
    path = Path(__file__).resolve().parents[1] / ".local" / "config.json"
    try:
        config = load_config(path)
    except FileNotFoundError:
        message = "Copy config.example.json to .local/config.json and set local preferences."
    except (json.JSONDecodeError, UnicodeError):
        message = "Configuration must contain valid UTF-8 JSON."
    except ValueError as error:
        message = str(error)
    except OSError:
        message = "Cannot read .local/config.json; check file access."
    else:
        print(json.dumps({"config_path": str(path), **config}, ensure_ascii=False))
        return 0

    print(json.dumps({"error": "CONFIG_ERROR", "message": message}), file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
