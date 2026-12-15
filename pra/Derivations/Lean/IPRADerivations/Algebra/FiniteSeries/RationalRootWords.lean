import IPRADerivations.Algebra.FiniteSeries.RationalRootSlot

/-! # Comparing packed multivariable series by total degree

When both positions are used, adding their addresses also adds their
degrees. Otherwise the rational and modular products both vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Analysis.RationalAlgebra (multiply_congr)
open LeanProofs.IPRA.Analysis.RationalDivision (multiply_zero_left multiply_zero_right)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def scaledWordAt (p k F R S X d L i x a : PTm n) :=
  scaledSlot p k F R S X (quo i (wordBlock d L)) (inst2 wordMask i (pairT d L)) x a
omit [Coefficients] in
ipra_subst scaledWordAt [subst_scaledSlot,quo,subst_wordBlock,subst_inst2]

def scaledWords (p k F R S X d L A B : PTm n) :=
  Fm.all (lt (var 0) (wordLength (Syn.shift d) (Syn.shift L)) ⟶
    scaledWordAt (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R) (Syn.shift S)
      (Syn.shift X) (Syn.shift d) (Syn.shift L) (var 0)
      (entry (Syn.shift A) (var 0)) (entry (Syn.shift B) (var 0)))
omit [Coefficients] in
ipra_subst scaledWords [Syn.subst_shift,Syn.shift_subst,subst_scaledWordAt,subst_entry,subst_wordLength]

theorem scaled_words_at {p k F R S X d L A B i : PTm n}
    (h : Γ ⊢[PRAAx] scaledWords p k F R S X d L A B) (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] scaledWordAt p k F R S X d L i (entry A i) (entry B i) := by
  ipra_elim h at i with [hi] using [scaledWords,subst_scaledWordAt,subst_entry,subst_wordLength]

theorem scaled_word_pair [ModularCoefficients] {p k F R S X d L m i x y a b : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hm : Γ ⊢[PRAAx] lt m (wordLength d L)) (hi : Γ ⊢[PRAAx] lt i (succ m))
    (hx : Γ ⊢[PRAAx] scaledWordAt p k F R S X d L i x a)
    (hy : Γ ⊢[PRAAx] scaledWordAt p k F R S X d L (monus m i) y b) :
    Γ ⊢[PRAAx] scaledWordAt p k F R S X d L m (multiply x y) (coeffMul (pw p k) F R S a b) := by
  ipra_cases (eq_or_ne (inst2 wordMask i (pairT d L)) zero) as [left,off] with [hp,hq,hF,hR,hm,hi,hx,hy]
  · ipra_cases (eq_or_ne (inst2 wordMask (monus m i) (pairT d L)) zero) as [right,off]
      with [hp,hq,hF,hR,hm,hi,hx,hy,left]
    · have eq := eq_add_of_le (Common.le_of_lt_succ hi)
      have ok := (congrInst2 wordMask eq (.eqRefl _)).eqTrans
        (word_mask_add _ _ _ _ left right (lt_congr eq (.eqRefl _) hm))
      exact .andI (scaled_entry_product hp hq hF hR hx.andE₁ hy.andE₁
        (word_degree_split _ _ _ _ hm hi left right).andE₁) (.impI (.botE _ (Prf.hyp0.impE ok.wk)))
    · have nil := scaled_slot_off hp hy off
      exact scaled_slot_zero hp ((multiply_congr (.eqRefl _) nil.andE₁).eqTrans (multiply_zero_right _))
        ((mul_pair_congr _ _ _ _ (.eqRefl _) nil.andE₂).eqTrans (empty_product _ _ _ _ _))
  · have nil := scaled_slot_off hp hx off
    exact scaled_slot_zero hp ((multiply_congr nil.andE₁ (.eqRefl _)).eqTrans (multiply_zero_left _))
      ((mul_pair_congr _ _ _ _ nil.andE₂ (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _))

#print axioms scaled_words_at
#print axioms scaled_word_pair

end LeanProofs.IPRA.Algebra.FiniteSeries
