# RH

- [Generalized Riemann Hypothesis](Analysis/GeneralizedRiemannHypothesis/README.md)
  contains the Dirichlet GRH research article, its Lean formalization, and the
  standalone GRH proof development.
- [Primitive recursive arithmetic](Logic/PrimitiveRecursiveArithmetic/README.md)
  contains the ConciseIPRA proof system, machine-checked derivations in
  intuitionistic primitive recursive arithmetic (iPRA), and research on
  formalizing Dirichlet GRH in iPRA.

Run `lake build` from the root to build `ConciseIPRA`, `IPRADerivations`, and
`GRHArticle`. The [standalone GRH development](Analysis/GeneralizedRiemannHypothesis/Lean/grh/README.md)
has its own Lake project and Lean toolchain. The [iPRA bridge](Logic/PrimitiveRecursiveArithmetic/Bridge/README.md)
builds as `IPRABridge` in the [ProveIt workspace](https://github.com/VladimirReshetnikov/ProveIt).

The [commit map](docs/proveit-commit-map.tsv) links the original ProveIt commits
for both subtrees to their imported RH commits.
