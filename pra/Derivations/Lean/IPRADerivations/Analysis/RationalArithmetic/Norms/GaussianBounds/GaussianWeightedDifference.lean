import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianWeightedSlice
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalDistributivity
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! # Comparing two weighted sums through a common approximation

If both weights differ from a reference by at most twice the
specified allowance, their difference costs at most four times
that allowance. A factor of two for the translated values then
gives a bound of eight times the total allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra

open_ipra

open GaussianRationalDistanceOrder (distance_symmetric distance_triangle_same)
open GaussianRationalDistributivity (qmul_sub)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (qsub subst_qsub distanceBounded subst_distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P A D C g : PTm 2} {M x L y : PTm n}

def comparisonPieces (P A D C g : PTm 2) (M x L y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    relative (inst2 P (var 0) (Syn.shift x)) two one (Syn.shift y) ⋏
    distanceBounded (inst2 A (var 0) (Syn.shift x)) (inst2 C (var 0) (Syn.shift x))
      (two * inst2 g (var 0) (Syn.shift x)) (Syn.shift L) ⋏
    distanceBounded (inst2 D (var 0) (Syn.shift x)) (inst2 C (var 0) (Syn.shift x))
      (two * inst2 g (var 0) (Syn.shift x)) (Syn.shift L))

ipra_subst comparisonPieces [Syn.subst_shift,Syn.shift_subst,subst_relative,subst_inst2,
  subst_distanceBounded,PTm.subst_mul,InductTactics.subst_two]

theorem difference_sum (P A D : PTm 2) (M x : PTm n) :
    Γ ⊢[PRAAx] qsub (sum (qmul P A) M x) (sum (qmul P D) M x) ≐
      sum (qmul P (qsub A D)) M x := by
  ipra_qsum_congr [_hi]
  simp only [inst2,subst_qmul,subst_qsub]
  exact (qmul_sub _ _ _).eqSymm

theorem comparison_sum (hl : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] comparisonPieces P A D C g M x L y) :
    Γ ⊢[PRAAx] relative (qsub (sum (qmul P A) M x) (sum (qmul P D) M x))
      (two * (two * (two * ap2 (sumF g) M x))) L y := by
  have scale : Γ ⊢[PRAAx] ap2 (sumF (two*g + two*g)) M x ≐
      (two*two) * ap2 (sumF g) M x := by
    apply sum_scale_bounded
    ipra_enter [_hi] using [subst_inst2,PTm.subst_mul,InductTactics.subst_two]
    simp only [inst2,PTm.subst_add,PTm.subst_mul,InductTactics.subst_two]
    ipra_ring
  refine relative_congr (difference_sum P A D M x).eqSymm
    (congrMul (.eqRefl two) (scale.eqTrans (mul_assoc _ _ _))) (.eqRefl _) (.eqRefl _)
    (weighted_sum hl ?_)
  unfold pieces
  ipra_enter [hi] with [hl] using [subst_relative,subst_inst2]
  have at_i := h.allOpen.wk.impE hi
  simp only [inst2,subst_qsub,PTm.subst_add,PTm.subst_mul,InductTactics.subst_two]
  exact .andI at_i.andE₁ (distance_triangle_same _ _ _ _ _ _ hl at_i.andE₂.andE₁
    (distance_symmetric _ _ _ _ hl at_i.andE₂.andE₂))

#print axioms difference_sum
#print axioms comparison_sum

end LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra
