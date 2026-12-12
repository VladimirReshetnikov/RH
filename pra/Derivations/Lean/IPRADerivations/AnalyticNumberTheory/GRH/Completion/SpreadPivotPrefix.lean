import IPRADerivations.Analysis.Polynomials.Elimination.RowReduction.GaussianRationalEliminationLoop
import IPRADerivations.Core.RewriteTactics

/-! A suffix of new translated columns cannot change an earlier
pivot search. The two matrices may have different total widths. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPivotPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowElimination
  (pivot eliminate output_lookup entryValue normalizedPivot inverse subst_eliminate)
open GaussianRationalPivotSearch
  (eligible selected selected_correct selected_le_witness flag flag_cases witness_success
    tag tag_success tag_failure next_success next_failure subst_tag subst_next)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalReciprocal (reciprocal)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open GaussianTranslatedNonconstant (recode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sameRow (A B r M : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶
    cell (Syn.shift A) (Syn.shift r) (var 0) ≐ cell (Syn.shift B) (Syn.shift r) (var 0))

def samePrefix (A B R M : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift R) ⟶ sameRow (Syn.shift A) (Syn.shift B) (var 0) (Syn.shift M))

ipra_subst sameRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst samePrefix [Syn.subst_shift,Syn.shift_subst]

theorem read (A B R M r j : PTm n) (h : Γ ⊢[PRAAx] samePrefix A B R M)
    (hr : Γ ⊢[PRAAx] lt r R) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] cell A r j ≐ cell B r j := by
  have row : Γ ⊢[PRAAx] lt r R ⟶ sameRow A B r M := by
    ipra_simpa_inst [samePrefix,Fm.subst_imp,subst_lt,subst_sameRow] using h.allE r
  have atCell : Γ ⊢[PRAAx] lt j M ⟶ cell A r j ≐ cell B r j := by
    ipra_simpa_inst [sameRow,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_cell] using (row.impE hr).allE j
  exact atCell.impE hj

theorem symmetry (A B R M : PTm n) (h : Γ ⊢[PRAAx] samePrefix A B R M) :
    Γ ⊢[PRAAx] samePrefix B A R M := by
  unfold samePrefix
  ipra_enter [hr] with [h] using [subst_sameRow,subst_samePrefix]
  unfold sameRow
  ipra_enter [hj] with [h,hr] using [subst_cell,subst_samePrefix]
  exact (read _ _ _ _ _ _ h hr hj).eqSymm

theorem success (A B R M H j : PTm n) (h : Γ ⊢[PRAAx] samePrefix A B R M)
    (hj : Γ ⊢[PRAAx] lt j M) (hit : Γ ⊢[PRAAx] flag A R H j j ≐ one) :
    Γ ⊢[PRAAx] (flag B R H j j ≐ one) ⋏ le (selected B R H j j) (selected A R H j j) := by
  have ch := selected_correct _ _ _ _ _ hit
  have val := recode_congr (read _ _ _ _ _ _ h ch.andE₁ hj)
  have cand : Γ ⊢[PRAAx] eligible B H j j (selected A R H j j) :=
    .andI ch.andE₂.andE₁ (.impI (ch.andE₂.andE₂.wk.impE (val.wk.eqTrans Prf.hyp0)))
  exact .andI (witness_success _ _ _ _ _ _ ch.andE₁ cand) (selected_le_witness _ _ _ _ _ _ cand)

private theorem reciprocal_eq {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] reciprocal a ≐ reciprocal b := by
  ipra_congr (reciprocal (var 0) : PTm 1) with [h]

private theorem select_eq {a b a' b' : PTm n} (t : PTm n)
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] sel t a b ≐ sel t a' b' := by
  ipra_congr (sel (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl t,ha,hb]

theorem eliminate_prefix (A B R M N i j : PTm n)
    (fit : Γ ⊢[PRAAx] le M N) (h : Γ ⊢[PRAAx] samePrefix A B R M)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] samePrefix (eliminate A R M i j) (eliminate B R N i j) R M := by
  unfold samePrefix
  ipra_enter [hr] with [h,hi,hj,fit] using [subst_eliminate,subst_sameRow,subst_samePrefix]
  unfold sameRow
  ipra_enter [hk] with [h,hi,hj,hr,fit] using [subst_eliminate,subst_cell,subst_samePrefix]
  refine (output_lookup _ _ _ _ _ _ _ hr hk).eqTrans
    (Prf.eqTrans ?_ (output_lookup _ _ _ _ _ _ _ hr (lt_of_lt_of_le hk fit)).eqSymm)
  have unit := reciprocal_eq (recode_congr (read _ _ _ _ _ _ h hi hj))
  have head := qmul_congr unit (read _ _ _ _ _ _ h hi hk)
  exact select_eq _ head (qsub_congr (read _ _ _ _ _ _ h hr hk)
    (qmul_congr (read _ _ _ _ _ _ h hr hj) head))

theorem advance (A B R M N H I j : PTm n)
    (fit : Γ ⊢[PRAAx] le M N) (h : Γ ⊢[PRAAx] samePrefix A B R M)
    (old : Γ ⊢[PRAAx] H ≐ I) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] (tag A R H j j ≐ tag B R I j j) ⋏
      samePrefix (GaussianRationalPivotSearch.next A R M H j j)
        (GaussianRationalPivotSearch.next B R N I j j) R M := by
  ipra_rw [← old] using [subst_tag,subst_next,subst_samePrefix]
  have rev := symmetry A B R M h
  refine .orE (flag_cases A R H j j) ?_ ?_
  · have miss : (flag A R H j j ≐ zero) :: Γ ⊢[PRAAx] flag B R H j j ≐ zero := by
      refine .orE (flag_cases B R H j j) Prf.hyp0 ?_
      have hit := success (Γ := (flag B R H j j ≐ one) :: (flag A R H j j ≐ zero) :: Γ)
        B A R M H j rev.wk2 hj.wk2 Prf.hyp0
      exact succ_ne_zero' _ (a := zero) (hit.andE₁.eqSymm.eqTrans Prf.hyp1)
    refine .andI ((tag_failure _ _ _ _ _ Prf.hyp0).eqTrans (tag_failure _ _ _ _ _ miss).eqSymm) ?_
    ipra_rw [next_failure _ _ _ _ _ _ Prf.hyp0,next_failure _ _ _ _ _ _ miss] using [subst_samePrefix]
    exact h.wk
  · have hit := success A B R M H j h.wk hj.wk Prf.hyp0
    have back := success B A R M H j rev.wk hj.wk hit.andE₁
    have eq := le_antisymm back.andE₂ hit.andE₂
    refine .andI ((tag_success _ _ _ _ _ Prf.hyp0).eqTrans
      ((congrSucc eq).eqTrans (tag_success _ _ _ _ _ hit.andE₁).eqSymm)) ?_
    ipra_rw [next_success _ _ _ _ _ _ Prf.hyp0,next_success _ _ _ _ _ _ hit.andE₁,← eq]
      using [subst_samePrefix,subst_eliminate]
    exact eliminate_prefix A B R M N _ j fit.wk h.wk
      (selected_correct _ _ _ _ _ Prf.hyp0).andE₁ hj.wk

#print axioms advance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPivotPrefix
