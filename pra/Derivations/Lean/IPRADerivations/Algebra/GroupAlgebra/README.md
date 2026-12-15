# Group algebra of units modulo an integer

Back to [Algebra](../README.md).

A coefficient function takes a residue and a parameter. [Residue convolution](ResidueConvolution.lean) multiplies two functions by summing over pairs with the prescribed product modulo `q`. The proofs work directly with these sums in iPRA.

- [Associativity](Associativity.lean) changes the order of the finite sums.
- [The sum of the units](UnitSum.lean) gives an averaging identity without dividing by the size of the group.
- [Signed coefficients](SignedNorm.lean) represent differences of natural numbers and bound the ℓ¹ norm of a product.
- [Evaluation](RealEvaluation.lean) proves the certificate inequality for real characters.

The [single-index rules](../../Foundations/SingleIndexSums.lean) apply to arbitrary bounded sums. The files here retain the existing packet namespace for compatibility with their callers.
