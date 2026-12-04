# RH and intuitionistic primitive recursive arithmetic

- [Generalized Riemann hypothesis](Analysis/GeneralizedRiemannHypothesis/README.md)
  collects the article, research and Lean developments.
- [Primitive recursive arithmetic](Logic/PrimitiveRecursiveArithmetic/README.md)
  contains ConciseIPRA, its checked derivations, and the GRH translation plan.

## Lean workspaces

From the repository root, `lake build` builds `ConciseIPRA`,
`IPRADerivations` and `GRHArticle` with the root toolchain. The standalone
GRH proof has its own toolchain and Lake project. Run its build from
[its project directory](Analysis/GeneralizedRiemannHypothesis/Lean/grh/README.md).

The [IPRABridge sources](Logic/PrimitiveRecursiveArithmetic/Bridge/Lean) build
as the `IPRABridge` target in the [ProveIt](https://github.com/VladimirReshetnikov/ProveIt)
workspace because they import ProveIt's Diophantine consistency and Foundation
libraries. Run `lake build IPRABridge` from ProveIt after initializing its Lean
dependencies and submodules.

## History

The two directories were imported together from ProveIt `main` at
[`e70f01ef12a`](https://github.com/VladimirReshetnikov/ProveIt/commit/e70f01ef12ab5f10d495bc54d0cb9f8dadb06bb2).
Their paths are the same in this repository. Filtering the history gives
the imported commits new IDs. The
[commit map](docs/proveit-commit-map.tsv) connects original ProveIt commits
with their RH equivalents. A zero in the new-ID column indicates an
omitted commit. Historical replays that name an original commit or depend on
other ProveIt directories can use the pinned revision in ProveIt.
