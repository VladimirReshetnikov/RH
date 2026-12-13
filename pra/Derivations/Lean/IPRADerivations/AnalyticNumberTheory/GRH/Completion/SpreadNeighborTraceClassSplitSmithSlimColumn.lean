import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimEntry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimKron

/-! Absolute column sums of the three elementary factors occurring
in the first Smith basis. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd qzero canonical ofGaussian subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_add natural_point_one subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit splitDiagVal splitDiagVal_lt splitDiagVal_mid
  splitDiagVal_tail subst_splitDiagVal rightMap_diagSplit_right_at)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}
variable {C P F G W E Z M t m d r : PTm n}
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat zabs_mul zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_congr signed_zero signed_one subst_signed)
open SpreadNeighborDeterminantDivisor (signed_balance)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Ternary (numOf subst_numOf)
open GaussianRationalNaturalScale (natural_point_zero)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta subst_delta)
open Denominator (prime_pos first_place second_place)





private theorem spike_sum (h : Γ ⊢[PRAAx] lt i u) :
    Γ ⊢[PRAAx] ap2 (sumF (dB one)) u (pairT i zero) ≐ one := by
  have y := sum_delta (one : PTm 2) (x := zero) h
  simpa [inst2] using y

private theorem spike_at (i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (dB one) i (pairT j zero) ≐ eqb j i := by
  rw [inst2_dB,show ∀ (i x : PTm n), inst2 (one : PTm 2) i x = one by simp [inst2]]
  ipra_rw [fst_pair,Common.mul_one_right] using [subst_eqb]

theorem id_light (u : PTm n) : Γ ⊢[PRAAx] light (matId u) u one := by
  refine .andI (id_integer u) ?_
  ipra_enter [hj] using [subst_weight,subst_matId]
  refine le_congr (.eqRefl _) (spike_sum hj) ?_
  unfold weight
  apply sum_le_params
  ipra_enter [hi] with [hj] using [subst_matId,subst_inst2]
  have t := (size_congr (matId_at _ _ _ hi hj)).eqTrans (delta_size _ _)
  exact le_congr ((col_at _ _ _).eqTrans t).eqSymm (spike_at _ _).eqSymm (le_refl _)

private theorem cost_sum (A u j t : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift u) ⟶
      le (size (cell (Syn.shift A) (var 0) (Syn.shift j)))
        (eqb (Syn.shift j) (var 0) + eqb (Syn.shift t) (var 0)))) :
    Γ ⊢[PRAAx] le (weight A u j)
      (ap2 (sumF (dB one)) u (pairT j zero) + ap2 (sumF (dB one)) u (pairT t zero)) := by
  unfold weight
  ipra_sum_lin on u [hi]
  ipra_rw* [col_at,spike_at] using [subst_inst2]
  exact h.allOpen.wk.impE hi

theorem left_light (ht : Γ ⊢[PRAAx] lt t u) : Γ ⊢[PRAAx] light (left u t) u two := by
  refine .andI (left_integer u t) ?_
  ipra_enter [hj] with [ht] using [subst_weight,subst_left]
  refine le_congr (.eqRefl _) ((congrAdd (spike_sum hj) (spike_sum ht)).eqTrans (by ipra_ring)) ?_
  apply cost_sum
  ipra_enter [hi] with [hj] using [subst_left,subst_size,subst_cell,subst_eqb]
  exact left_size _ hi hj

theorem two_light : Γ ⊢[PRAAx] light (left one zero) one one := by
  refine .andI (left_integer _ _) ?_
  ipra_enter [hj] using [subst_weight,subst_left]
  have d := le_antisymm (Common.le_of_lt_succ hj) (zero_le _)
  ipra_rw [d] using [subst_weight]
  refine le_congr (.eqRefl _) (spike_sum (lt_congr d (.eqRefl _) hj)) ?_
  unfold weight
  apply sum_le_params
  ipra_enter [hi] using [subst_left,subst_inst2]
  exact le_congr ((col_at _ _ _).eqTrans (pivot_size zero hi (le_refl _))).eqSymm
    (spike_at _ _).eqSymm (le_refl _)

#print axioms id_light
#print axioms left_light
#print axioms two_light

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
