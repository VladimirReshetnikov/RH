# Guidance for agents

## Reporting bugs

Write each report for a maintainer who has never seen this repository or any
of our previous reports. Open with what you were trying to do, which project
and tool you were using, and why the problem matters. Expand project-specific
abbreviations on first use. Links to earlier issues can supplement that context.

Use separate **Expected behavior** and **Actual behavior** sections. State the
specific result you expected and why. Describe what you observed under the same
conditions, with the relevant error or measurements. Distinguish observations
from suspected causes.

Include enough information to reproduce the problem. Give the relevant versions,
platform, source revision or minimal example, and commands. Mention cache state,
worker count, or resource limits when they affect the result.

### Example opening for a Leap report

> I used Leap 4.36-0.11 on Linux x86-64 to build two targets in the
> [RH repository](https://github.com/VladimirReshetnikov/RH/tree/abd6724298c1ccdddc2d9dd0258f98099d05342b).
> Its `pra` library formalizes intuitionistic primitive recursive arithmetic
> (iPRA) in Lean. I was checking whether the build report reliably identifies
> modules that depend on stand-ins.
>
> **Expected behavior**
>
> When Leap reuses identical compiled artifacts, their dependency information
> should stay the same.
>
> **Actual behavior**
>
> Both builds succeeded. The second reused all 136 project modules with
> identical hashes, but `onStandIns` changed from `true` to `false` for 135 of
> them in `status.jsonl`.

The [reproduction steps for this example](https://github.com/zksecurity/leap/issues/190#issuecomment-7882514696)
show how to specify the initial cache state and the commands for both runs.
