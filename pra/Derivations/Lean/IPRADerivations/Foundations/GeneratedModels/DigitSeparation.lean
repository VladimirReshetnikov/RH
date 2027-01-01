import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.GeneratedModels.PairDecoding
import IPRADerivations.Foundations.GeneratedModels.TermInduction
import IPRADerivations.Foundations.RadixUniqueness

/-! # Separating packed arrays by a named digit

Bounded search finds a coordinate at which two distinct words differ.
The word length and all three array dimensions may be nonstandard. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionRadix (eq_of_digits)
open ModelCompleteness (PRAModel)
open RuntimePermutationWords (digit subst_digit)

/-- There is no restriction on the digit position. -/
theorem RuntimePermutationWords.digit_lt {n : ℕ} {Γ : List (Fm PTm n)}
    {q : PTm n} (w i : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (digit q w i) q :=
  (div_mod_at (Common.pos_of_one_le hq)).andE₂

namespace GeneratedModels

variable {M : PRAModel} {z : M.V} {q L i j A B f : PTm 1}

theorem digit_gap (hq : le one q ∈ theory M z) (hi : lt i (pw q L) ∈ theory M z)
    (hj : lt j (pw q L) ∈ theory M z) (ne : neg (i ≐ j) ∈ theory M z) :
    ∃ s, lt s L ∈ theory M z ∧ neg (digit q i s ≐ digit q j s) ∈ theory M z := by
  obtain ⟨s,hs,miss⟩ := (TermHull.counterexample_iff M z
    (digit (Syn.shift q) (Syn.shift i) (var 0) ≐ digit (Syn.shift q) (Syn.shift j) (var 0))
    trivial L).mp fun each => ne (ipra_fact [hq,hi,hj,each] =>
      eq_of_digits q L i j hq hi hj (each.allOpen.wk.impE .hyp0))
  simp only [Fm.subst_eq,subst_digit,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] at miss
  exact ⟨s,hs,miss⟩

/-- Blocks are stored consecutively and each block has A rows of B digits. -/
theorem block_digit_gap (hq : le one q ∈ theory M z)
    (hi : lt i (pw q ((A*B)*f)) ∈ theory M z) (hj : lt j (pw q ((A*B)*f)) ∈ theory M z)
    (ne : neg (i ≐ j) ∈ theory M z) :
    ∃ p a b, lt p f ∈ theory M z ∧ lt a A ∈ theory M z ∧ lt b B ∈ theory M z ∧
      neg (digit q i ((A*B)*p+(B*a+b)) ≐ digit q j ((A*B)*p+(B*a+b))) ∈ theory M z := by
  obtain ⟨s,hs,gap⟩ := digit_gap hq hi hj ne
  have h := ipra_fact [hs] => lt_congr (.eqRefl _) (mul_comm _ _) hs
  obtain ⟨p,u,hp,hu,e⟩ := decode_rectangle h
    (ipra_fact [h] => OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) h))
  obtain ⟨a,b,ha,hb,d⟩ := decode_rectangle hu
    (ipra_fact [hu] => OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) hu))
  refine ⟨p,a,b,hp,ha,hb,?_⟩
  ipra_derive [e,d,gap]
  have index := e.eqTrans (congrAdd (mul_comm p (A*B)) (d.eqTrans (congrAdd (mul_comm a B) (.eqRefl _))))
  ipra_rw [← index] using [neg,subst_digit]
  exact gap

#print axioms RuntimePermutationWords.digit_lt
#print axioms digit_gap
#print axioms block_digit_gap

end GeneratedModels
end LeanProofs.IPRA.Foundations
