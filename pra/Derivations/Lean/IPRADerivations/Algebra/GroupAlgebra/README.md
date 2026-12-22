# Group algebra of units modulo an integer

Back to [Algebra](../README.md).

A coefficient function takes a residue and a parameter. [Residue convolution](ResidueConvolution.lean) multiplies two functions by summing over pairs with the prescribed product modulo `q`. The proofs work directly with these sums in iPRA.

- [Associativity](Associativity.lean) changes the order of the finite sums.
- [The sum of the units](UnitSum.lean) gives an averaging identity without dividing by the size of the group.
- [Signed coefficients](SignedNorm.lean) represent differences of natural numbers and bound the ℓ¹ norm of a product.
- [Evaluation](RealEvaluation.lean) proves the certificate inequality for real characters.
- [Weighted residue tables](EvaluatorTable.lean) collect a finite weight sequence by residue class. The theorem `tab_eval` recovers the weighted character sum, and `reg_eval_mean_zero` shows how the regularization changes its scale.
- [Gaussian norms](GaussianNorm.lean) bound the ℓ¹ norm of a sum or product from its signed real and imaginary parts. The [quartic character evaluator](../../AnalyticNumberTheory/GRH/Arithmetic/Gaussian/GaussianEval.lean) uses this product bound at `i`.
- [Gaussian distances](GaussianDistance.lean) compare the norms of two values by applying the [signed pair bounds](../../Foundations/NaturalDistance.lean) to each coordinate.

The [single-index rules](../../Foundations/SingleIndexSums.lean) apply to arbitrary bounded sums. The residue calculations retain their packet namespace for compatibility. The Gaussian results use `LeanProofs.IPRA.Algebra.GaussianNorm`.
