import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.SpreadSplitSlots

/-! An inverse index outside the support interval costs nothing
when the corresponding summand is zero. The forward map and
the inverse are shared by all rows. -/

set_option autoImplicit false
set_option maxHeartbeats 255000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianRationalPartialReindex (crossed rowSupport columnSupport partial_reindex_sum)
open GaussianRationalPermutationSum (mappedBody inst2_mappedBody)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianTranslatedNonconstant (recode_congr)
open GaussianRationalMonicReconstruction (recode_zero)
open SpreadClassPairing (liftBody lift_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def selected (T P : PTm 2) := mappedBody (liftBody T) (fromList P)

def vanishesOff (T Q : PTm 2) (V G w x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶
    le (Syn.shift V) (inst2 Q (var 0) (Syn.shift w)) ⟶ inst2 T (var 0) (Syn.shift x) ≐ qzero)

ipra_subst vanishesOff [Syn.subst_shift,Syn.shift_subst,subst_qzero]

theorem selected_at (T P : PTm 2) (i w x : PTm n) :
    Γ ⊢[PRAAx] inst2 (selected T P) i (pairT w x) ≐ inst2 T (inst2 P i w) x := by
  unfold selected
  rw [inst2_mappedBody]
  exact (lift_at _ _ _ _).eqTrans (congrInst2 T (list_at _ _ _ _) (.eqRefl _))

theorem off_at (T Q : PTm 2) (V G w x j : PTm n) (h : Γ ⊢[PRAAx] vanishesOff T Q V G w x)
    (hj : Γ ⊢[PRAAx] lt j G) (ho : Γ ⊢[PRAAx] le V (inst2 Q j w)) :
    Γ ⊢[PRAAx] inst2 T j x ≐ qzero := by
  ipra_elim h at j with [hj,ho] using [vanishesOff,subst_qzero]

theorem restrict_sum (T P Q : PTm 2) (V G w x : PTm n) (h : Γ ⊢[PRAAx] slots P Q V G w)
    (off : Γ ⊢[PRAAx] vanishesOff T Q V G w x) :
    Γ ⊢[PRAAx] sum (selected T P) V (pairT w x) ≐ sum T G x := by
  refine (partial_reindex_sum (selected T P) (liftBody T) _ _ _ _ _ (slot_edges _ _ _ _ _ _ h)
    ?_ ?_).eqTrans ?_
  · unfold rowSupport
    ipra_enter [hi,ho] with [h] using [subst_slots,GaussianTranslatedNonconstant.subst_recode]
    have e := le_congr (.eqRefl _) (list_at _ _ _ _) ho
    exact lt_irrefl _ _ (le_trans (outward _ _ _ _ _ _ h hi).andE₁ e)
  · unfold columnSupport
    ipra_enter [hj] with [h,off] using [subst_slots,subst_vanishesOff,GaussianTranslatedNonconstant.subst_recode]
    refine .andI ?_ ?_
    · ipra_enter [hi] with [h,hj] using [subst_slots]
      have k := lt_congr (list_at _ _ _ _) (.eqRefl _) hi
      have back := inward _ _ _ _ _ _ h hj k
      refine recode_congr ((selected_at _ _ _ _ _).eqTrans ?_)
      exact (congrInst2 T ((congrInst2 P (list_at _ _ _ _) (.eqRefl _)).eqTrans back) (.eqRefl _)).eqTrans
        (lift_at _ _ _ _).eqSymm
    · ipra_enter [ho] with [off,hj] using [subst_vanishesOff]
      have out := le_congr (.eqRefl _) (list_at _ _ _ _) ho
      exact (recode_congr ((lift_at _ _ _ _).eqTrans (off_at _ _ _ _ _ _ _ off hj out))).eqTrans recode_zero
  · ipra_qsum_congr [hj]
    exact lift_at _ _ _ _

#print axioms selected_at
#print axioms restrict_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
