import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairLiteral

/-! Compare the programs on single translates before fixing the
score or the number of greedy steps. Restriction to the first
s columns and repetition of labels do not change the error. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalFiberVandermonde (table_lookup)
open SpreadColumnBasis (ambient ambient_at)
open SpreadGreedySequence (history subst_history)
open SpreadTranslateTuple (labels subst_labels)
open SpreadTranslateStack (stack width subst_stack subst_width)
open SpreadTranslatedTable (translate subst_translate)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalCrossStack (subst_adjust)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def translateFits (T T' : PTm 3) (a h d y E R : PTm n) : Fm PTm n :=
  .all (le (var 0) (Syn.shift a) ⟶
    fits true (translate T' (Syn.shift h) (Syn.shift d) (var 0) (Syn.shift y))
      (translate T (Syn.shift h) (Syn.shift d) (var 0) (Syn.shift y))
      (Syn.shift h) (Syn.shift d) (Syn.shift E) (Syn.shift R))

ipra_subst translateFits [Syn.subst_shift,Syn.shift_subst,subst_translate,subst_fits]

theorem history_cell (T : PTm 3) (σ : PTm 1) (b h d s x y t j : PTm n)
    (e : Γ ⊢[PRAAx] inst1 σ x ≐ y) (small : Γ ⊢[PRAAx] le s d)
    (ht : Γ ⊢[PRAAx] lt t h) (hj : Γ ⊢[PRAAx] lt j (width b s)) :
    let g := entry (labels b) (quo j s)
    Γ ⊢[PRAAx] cell (stack (ambient σ T) b h s x) t j ≐ cell (translate T h d g y) t (rem j s) := by
  intro g
  have hs := OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) hj)
  have hj' := lt_of_lt_of_le (div_mod_at (x := j) (Common.pos_of_one_le hs)).andE₂ small
  exact (SpreadTranslateStack.read _ _ _ _ _ _ _ ht hj).eqTrans
    ((ambient_at σ T _ _ g _ _ e).eqTrans (table_lookup T h d _ t _ ht hj').eqSymm)

variable (T T' : PTm 3) (σ : PTm 1) (q : PTm 2) (K a h d s x y E R : PTm n)

theorem history_pair (t j : PTm n)
    (e : Γ ⊢[PRAAx] inst1 σ x ≐ y) (small : Γ ⊢[PRAAx] le s d)
    (field : Γ ⊢[PRAAx] fstT x ≐ a) (p : Γ ⊢[PRAAx] translateFits T T' a h d y E R)
    (ht : Γ ⊢[PRAAx] lt t h) (hj : Γ ⊢[PRAAx] lt j (width (history q K x) s)) :
    let b := history q K x
    Γ ⊢[PRAAx] distanceBounded (point (cell (stack (ambient σ T') b h s x) t j))
      (cell (stack (ambient σ T) b h s x) t j) E R := by
  intro b
  let g := entry (labels b) (quo j s)
  have hs := Common.pos_of_one_le (OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) hj))
  have hk := Division.quo_lt_of_lt_mul hs (lt_congr (.eqRefl j) (mul_comm (length (labels b)) s) hj)
  have bound := le_congr (.eqRefl g) field ((history_bound q K x _).impE hk)
  have test : Γ ⊢[PRAAx] fits true (translate T' h d g y) (translate T h d g y) h d E R := by
    ipra_elim p at g with [bound] using [translateFits,subst_fits,subst_translate]
  have hj' := lt_of_lt_of_le (div_mod_at (x := j) hs).andE₂ small
  exact distance_congr (point_congr (history_cell T' σ _ _ _ _ _ _ _ _ e small ht hj).eqSymm)
    (history_cell T σ _ _ _ _ _ _ _ _ e small ht hj).eqSymm (.eqRefl _) (.eqRefl _)
    (fit_at true test ht hj')

theorem history_fits (e : Γ ⊢[PRAAx] inst1 σ x ≐ y) (small : Γ ⊢[PRAAx] le s d)
    (field : Γ ⊢[PRAAx] fstT x ≐ a) (p : Γ ⊢[PRAAx] translateFits T T' a h d y E R) :
    let b := history q K x
    Γ ⊢[PRAAx] fits true (stack (ambient σ T') b h s x) (stack (ambient σ T) b h s x)
      h (width b s) E R := by
  dsimp only
  unfold fits fitRow
  ipra_enter [ht,hj] with [e,small,field,p] using [subst_inst1,subst_translateFits,subst_adjust,
    subst_stack,subst_history,subst_width,subst_cell]
  exact history_pair T T' σ q _ _ _ _ _ _ _ _ _ _ _ e small field p ht hj

#print axioms history_cell
#print axioms history_pair
#print axioms history_fits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
