# `IPRABridge` Lean sources

Back to [Bridge README](../README.md). See also [`../SYMBOLS.md`](../SYMBOLS.md).

This directory is the Lean source root for the opt-in `IPRABridge` library (built in the ProveIt workspace, not the root `RH` `lakefile.toml`).

| Path | Role |
|---|---|
| [`IPRABridge.lean`](IPRABridge.lean) | Public umbrella entry point re-exporting `IPRABridge.ScopedSequents` (closed, open, and scoped Foundation–ConciseIPRA proof transports). |
| [`IPRABridge/`](IPRABridge/README.md) | The 19 implementation modules and 7 check modules under [`IPRABridge/Checks/`](IPRABridge/Checks/README.md). |
