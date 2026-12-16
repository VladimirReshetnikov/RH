import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySpan
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedSelection

/-! # A step of the rank recurrence on a different pool of columns

The moment calculation uses P A Q. The greedy algorithm takes its
columns from Y, whose image contains the image of P A Q. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6900

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric metricProjector
  matTrace matTrace_mul_cyclic matTrace_congr_matEq matTrace_id)
open RationalMetricTraceInequalities (rectMetricAdjoint isMetricIsometry)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalOrthogonalBasis (absorbBasis absorbRank absorbGain absorbCols_kernel_complement subMat_full)
open RationalGreedySubspaceSelection (greedyBasis greedyRank greedyPick greedy199Param
  translateBlockBody inst2_translateBlockBody greedyPick_maximal_gain greedyPick_in_range
  greedyRank_succ greedyBlocks_invariant greedyBlocks_rankSequence greedyRankBody greedyParam
  inst2_greedyRankBody)
open RationalMetricTraceInequalities (orthProjector)
open RationalDivision (rationalEq_of_eq)
open private inPamb_translateBlock from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
open RationalProjectedEnergy (retainedEnergy secondBound nearIdentity gramOp first_bound
  projected_budget projected_inside projected_moment preserves)
open RationalGreedySubspaceSelection (greedy_199_200_step_gain_of_budget)
open RationalArgmin (rationalEq transitive)
open RationalArithmetic (multiply_monotone)
open GaussianRationalSyntheticBounds (natCode_nonnegative)

theorem pool_step (U : PTm 2) (G H P Q A Y C N m s k v a b K y i : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (hq : Γ ⊢[PRAAx] orthProjector H Q s)
    (tr : Γ ⊢[PRAAx] rationalEq (matTrace P m) (natCode v))
    (hN : Γ ⊢[PRAAx] le one N) (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (comm : Γ ⊢[PRAAx] preserves U P N m y)
    (hb : Γ ⊢[PRAAx] le (num 1000) b) (hv : Γ ⊢[PRAAx] le one v)
    (ha : Γ ⊢[PRAAx] le one a) (size : Γ ⊢[PRAAx] le a s)
    (loss : Γ ⊢[PRAAx] le (monus (pw b (num 8)) one * s) (pw b (num 8) * a))
    (kpos : Γ ⊢[PRAAx] le one K) (kbound : Γ ⊢[PRAAx] le K (pw b two))
    (near : Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b)
    (first : Γ ⊢[PRAAx] retainedEnergy G H (matMul P (matMul A Q m s s) m m s) m s a b)
    (second : Γ ⊢[PRAAx] secondBound U G H A N m s v b y)
    (sub : Γ ⊢[PRAAx] inside U P Y N m k y)
    (factor : Γ ⊢[PRAAx] matEq (matMul Y C m k s) (matMul P (matMul A Q m s s) m m s) m s)
    (gap : let z := greedy199Param G zero Y m k y
      Γ ⊢[PRAAx] lt (K * greedyRank (translateBlockBody U) G N m k z i) (monus K one * v)) :
    let z := greedy199Param G zero Y m k y
    let r := greedyRank (translateBlockBody U) G N m k z i
    let t := greedyRank (translateBlockBody U) G N m k z (succ i)
    Γ ⊢[PRAAx] le (num 200*v*r + num 199*a*v) (num 200*v*t + num 199*a*r) := by
  intro z r t
  let W := translateBlockBody U
  let X := matMul P (matMul A Q m s s) m m s
  let V := greedyBasis W G N m k z i
  have fix := inPamb_translateBlock U G zero P Y N m k y sub
  have inv := greedyBlocks_invariant W G P N m k z i gs gp pr hN fix
  have pos := inv.andE₁
  have nz := symmetric_positive_nonzero _ _ (metricGram_symmetric G V m r gs) pos
  have hr := ambient_bound G P V m r v gs gp pr tr nz inv.andE₂.andE₁
  have hb1 : Γ ⊢[PRAAx] le one b := le_trans (OrderTactics.one_le_num (by decide)) hb
  have gain := greedy_199_200_step_gain_of_budget U G H P V X N m r s v a b K y gs gp hs hp pos
    pr inv.andE₂.andE₁ tr hN iso (projected_inside U _ s pr comm)
    (projected_budget gs gp hs hp pr hq hb1 near) hb hv (le_trans ha size) size loss kbound
    (rank_gap kpos hr gap)
    (transitive (multiply_monotone _ _ _ (natCode_nonnegative _)
      (projected_moment U A gs gp hs hp pr hq hN comm)) second)
    (transitive first (multiply_monotone _ _ _ (natCode_nonnegative _) (first_bound U H X s hN iso)))
  have cmp := greedy_gain_le U H zero y gs gp pos hN factor
  let B := inst2 W (greedyPick W G V r N m k z) z
  have next := (greedyRank_succ (Γ := Γ) W G N m k z i).eqTrans
    (absorbCols_kernel_complement G V B m r k gs gp pos).andE₂.andE₂.andE₁
  exact gain_recurrence hr next (le_trans gain.andE₂ (mul_le_mul_left _ cmp))

#print axioms pool_step

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
