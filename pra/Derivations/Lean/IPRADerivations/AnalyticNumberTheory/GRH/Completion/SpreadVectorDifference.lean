import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalValueEquality
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalPivotRowBasis
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Foundations.BoundedInductTactic

/-! Two coefficient lists give the same original row values whenever
they agree on the pivot rows. Both lists can contain raw scalar codes. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadVectorDifference

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qmul_congr)
open GaussianCoefficientNormOrder (qsub_self)
open GaussianRationalFiniteSum (sum_succ sum_canonical)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianRationalValueEquality (recode_eq_iff_difference_zero)
open GaussianRationalRowElimination (shape rowDot subst_rowDot dot_body_at empty_dot nullRows null_at)
open GaussianRationalPivotRowBasis (pivotRows pivot_rows_null_iff)
open GaussianRationalRankNullityCriterion (rank)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode subst_sequence entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def body : PTm 2 :=
  qsub (entry (fstT (var 1)) (var 0)) (entry (sndT (var 1)) (var 0))

def difference (N x y : PTm n) := sequence body N (pairT x y)

ipra_subst difference

theorem read (N x y j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (difference N x y) j ≐ qsub (entry x j) (entry y j) := by
  refine (sequence_decode body hj).eqTrans ?_
  ipra_eval [body,subst_qsub,subst_entry]

theorem dot (A N x y i k : PTm n) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] rowDot A k (difference N x y) i ≐ qsub (rowDot A k x i) (rowDot A k y i) := by
  ipra_binduct_upto k using [subst_rowDot,subst_difference,subst_qsub]
  · exact (empty_dot _ _ _).eqTrans ((qsub_congr (empty_dot _ _ _) (empty_dot _ _ _)).eqTrans
      (qsub_self _)).eqSymm
  · ipra_step [ih,hj] with [hk] using [subst_rowDot,subst_difference,subst_qsub]
    have e := read _ (Syn.shift x) (Syn.shift y) _ (lt_of_lt_of_le hj hk)
    refine (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans
      ((qadd_congr ih ?_).eqTrans ((GaussianNameArithmetic.sum_difference _ _ _ _).eqSymm.eqTrans
        (qsub_congr (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm
          (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm)))
    exact (dot_body_at _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) e).eqTrans
      ((multiplication_difference _ _ _).eqSymm.eqTrans
        (qsub_congr (dot_body_at _ _ _ _).eqSymm (dot_body_at _ _ _ _).eqSymm)))

theorem from_pivots (A M N x y i : PTm n) (hA : Γ ⊢[PRAAx] shape A M N)
    (hi : Γ ⊢[PRAAx] lt i M)
    (h : Γ ⊢[PRAAx] nullRows (pivotRows A M N) (rank A M N) N (difference N x y)) :
    Γ ⊢[PRAAx] rowDot A N x i ≐ rowDot A N y i := by
  have e := null_at _ _ _ _ _ ((pivot_rows_null_iff _ _ _ _ hA).iffMp h) hi
  have keys := (recode_eq_iff_difference_zero _ _).iffMpr
    ((dot A N x y i N (le_refl _)).eqSymm.eqTrans e)
  exact (recode_eq _ (sum_canonical _ _ _)).eqSymm.eqTrans
    (keys.eqTrans (recode_eq _ (sum_canonical _ _ _)))

#print axioms from_pivots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadVectorDifference
