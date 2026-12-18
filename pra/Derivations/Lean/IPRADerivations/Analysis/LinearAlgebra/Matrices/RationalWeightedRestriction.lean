import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalModelRestriction

/-! # Weighted errors on the support of a coefficient

A weighted error bound is unchanged by restricting the model to a
fiber supporting the coefficient. Only the character computation
needs the restricted model. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total args total_pos mean_bound)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE_congr)
open RationalMatrixFamilies (supportedOn weighted_defect_kept sum_agrees)
open RationalMetricTraceInequalities (rectMetricAdjoint hsNormSq_congr_matEq)
open RationalSignedPairing (canonical_complement)
open Regular (central_invariant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U tag : PTm 2}
  {q p d f G H A m s N b x z j : PTm n}

theorem error_on_support (D : ProjectionData n)
    (h : Γ ⊢[PRAAx] supportedOn D.coeff tag N D.coeffArg z j)
    (err : Γ ⊢[PRAAx] D.weightedError U G H A m s b N x) :
    Γ ⊢[PRAAx] (D.onFiber tag z j s).weightedError U G H A m s b N x := by
  have eq := sum_agrees (weighted_defect_kept U D.model (rectMetricAdjoint G H A m s)
    A s m x D.modelArg h)
  exact rationalLE_congr (multiply_congr (.eqRefl _) (hsNormSq_congr_matEq eq)) (.eqRefl _) err

theorem weighted_from_seeds (D : ProjectionData n) (W r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (support : let N := total q p d f
      let K := D.fromSeeds W r N (args q p d f)
      Γ ⊢[PRAAx] supportedOn K.coeff tag N K.coeffArg z j)
    (chars : Γ ⊢[PRAAx] (D.onFiber tag z j s).characterTest s (total q p d f) (args q p d f))
    (err : Γ ⊢[PRAAx] (D.fromSeeds W r (total q p d f) (args q p d f)).weightedError
      U G H A m s b (total q p d f) x) :
    let N := total q p d f
    let u := args q p d f
    let K := ((D.fromSeeds W r N u).onFiber tag z j s).withConjugation N u
    Γ ⊢[PRAAx] K.weightedTests U G H A m s b N x := by
  intro N u K
  have pos := total_pos d f hq hp
  have inv := central_invariant hq hp (D.fromSeeds_central W r d f hq hp) (canonical_complement _ pos)
  exact .andI pos (.andI inv (.andI (mean_bound hq hp chars)
    ((D.fromSeeds W r N u).error_on_support support err)))

#print axioms error_on_support
#print axioms weighted_from_seeds

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData
