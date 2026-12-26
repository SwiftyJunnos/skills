---
name: t3-simlock-defaults
description: Use in T3 Code before opening or using an iOS simulator, Android emulator, or test phone. Select the configured Simlock pool by default across projects. Applies only when T3 device_* tools are available, not to standalone coding agents or device CLIs.
---

# T3 Code Simlock defaults

These defaults apply only to T3 Code sessions with `device_*` tools. Keep the vendor-provided `simlock` skills unchanged.

## Local configuration

Resolve `<skill-directory>` from this skill's location in the session catalog, not from the current project directory.
On first setup, copy `config.example.json` to `.local/config.json` inside that directory and set the local preferences.
The skill's `.gitignore` excludes `.local/`; share the example and instructions, not the local file.

Before each device task, read the current configuration:

```sh
python3 "<skill-directory>/scripts/read_config.py"
```

The loader is read-only. If it reports an error, fix the configuration before opening a device.

- `host_id`: match this exact Simlock host ID when set. A missing match is an error, not a reason to try another host.
- `host_label`: when `host_id` is null, match this exact label.
- When both selectors are null, use the only ready Simlock host. If several are ready, ask which to use and save the choice locally.
- `max_leases_per_session`: the positive integer limit on this session's T3 leases. A project skill that names a higher limit for one of its runs (for example a two-device E2E) sets the limit for that run only; every other device task keeps this value.

Keep runtime state in T3 and Simlock. Discover host readiness, device IDs, ownership and capacity through their tools each time.
Store no tokens, lease IDs, device inventories or run history in the skill or its local preferences.

## Device workflow

1. Finish device-free compilation (`build` or `build-for-testing` with `-destination 'generic/platform=iOS Simulator'`) before leasing a simulator so slots are held only during active device execution.
2. Load the installed `simlock` skill through the session's skill catalog and complete its setup and installed-rules checks.
3. Call `device_list` and select a ready host with `kind: "simlock"` using the configuration rules above. Pass its returned `hostId` and catalog device `id` explicitly to `device_open`.
4. Let T3 acquire and renew the lease and manage connection and authentication. Drive the leased device with the bound `agent-device` command it returns. The standalone proxy-connect examples in `simlock instructions` are for other connection paths.
5. Stay within the configured session lease limit. Use T3's leases for this work; separate Simlock CLI or MCP leases would reserve additional devices.
6. When the pool is busy, wait for capacity or continue device-independent work. Follow the tool's recovery advice after a timeout. Report a missing, unavailable or ambiguous Simlock host; do not fall back to the `local` host or boot an unmanaged device.
7. Run simulator XCTest suites with `test-without-building` against the prebuilt artifacts on the leased device and parallel simulator cloning disabled (`-parallel-testing-enabled NO`). Follow the installed Simlock rules for builds that use its private device set.
8. Call `device_close` for this session's devices immediately after tests or captures finish, before writing reports or starting unrelated edits. Other sessions keep their own leases.

The worker's global running limit controls actual iOS and Android execution together. T3's source request limit may be higher to admit waiting sessions; local preferences do not change either limit.
