import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimWeight
import IPRADerivations.Foundations.SumFlatten

/-! Product identity for the absolute column sums of tensor factors. -/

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





open LeanProofs.IPRA.Foundations.SumFlatten (flB flatten inst2_flB)

def terms : PTm 3 :=
  inst2 colBody (var 0) (fstT (var 2)) * inst2 colBody (var 1) (sndT (var 2))

theorem terms_at (x y i j : PTm n) :
    Γ ⊢[PRAAx] inst3 terms i j (pairT x y) ≐ inst2 colBody i x * inst2 colBody j y := by
  ipra_eval [inst3,terms,inst2,colBody,subst_size,subst_cell]
  simp [inst2,colBody,subst_size,subst_cell]
  exact .eqRefl _

theorem terms_row (u x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB terms) i (pairT u (pairT x y)) ≐
      inst2 colBody i x * ap2 (sumF colBody) u y := by
  refine (oB_at _ _ _ _).eqTrans ?_
  apply sum_scale_bounded
  ipra_enter [_hj] using [subst_inst2]
  rw [inst2_rowB]
  ipra_rw [fst_pair,snd_pair] using [subst_inst3]
  exact terms_at _ _ _ _

theorem flat_terms (m x y : PTm n) (hu : Γ ⊢[PRAAx] u ≐ succ (pred u)) :
    Γ ⊢[PRAAx] ap2 (sumF (flB terms)) (m*u) (pairT u (pairT x y)) ≐
      ap2 (sumF colBody) m x * ap2 (sumF colBody) u y := by
  refine (flatten terms hu m).eqTrans (Prf.eqTrans ?_ (mul_comm _ _))
  apply sum_scale_bounded
  ipra_enter [_hi] using [subst_inst2,subst_ap2]
  exact (terms_row _ _ _ _).eqTrans (mul_comm _ _)

theorem flat_at (A B i j v u : PTm n) :
    Γ ⊢[PRAAx] inst2 (flB terms) v (pairT u (pairT (pairT A i) (pairT B j))) ≐
      size (cell A (quo v u) i) * size (cell B (rem v u) j) := by
  rw [inst2_flB]
  ipra_rw* [fst_pair,snd_pair] using [subst_inst3,quo,rem]
  exact (terms_at _ _ _ _).eqTrans (congrMul (col_at _ _ _) (col_at _ _ _))

#print axioms terms_at
#print axioms terms_row
#print axioms flat_terms
#print axioms flat_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
