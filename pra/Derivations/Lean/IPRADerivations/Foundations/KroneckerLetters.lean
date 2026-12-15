import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.KroneckerDegrees

/-! # Single letters in the Kronecker encoding

A one-letter sequence encodes the corresponding power of the
radix, and its word has degree one if that degree fits. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Foundations.KroneckerDegrees

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker
  (labelRange labelPowerSum label_power_sum_congr label_power_sum_as_substitution label_counts_total_degree)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def letter (a : PTm n) := sequence (var 1) one a
ipra_subst letter

theorem letter_at (a i : PTm n) (hi : Γ ⊢[PRAAx] lt i one) :
    Γ ⊢[PRAAx] entry (letter a) i ≐ a := by
  simpa [inst2,letter] using
    sequence_decode (Γ := Γ) (var 1) (x := a) hi

theorem letter_range (a N : PTm n) (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] labelRange (letter a) one N := by
  unfold labelRange
  ipra_enter [hi] with [ha] using [subst_letter]
  exact lt_congr (letter_at _ _ hi).eqSymm (.eqRefl _) ha

theorem letter_power (a b : PTm n) :
    Γ ⊢[PRAAx] labelPowerSum (letter a) b one ≐ pw b a := by
  refine (label_power_sum_congr (var 1) (pw b a) (letter a) b one ?_).eqSymm.eqTrans ?_
  · ipra_enter [hi] using [subst_letter,pw,subst_ap2]
    simp only [inst2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
    exact congrPw (.eqRefl _) (letter_at _ _ hi).eqSymm
  · have h := (sum_succ (Γ := Γ) (var 1) zero (pw b a)).eqTrans
      ((congrAdd (sum_zero _ _) (.eqRefl _)).eqTrans (zero_add _))
    simpa using h

#print axioms letter_at
#print axioms letter_range
#print axioms letter_power

theorem word_letter (T U i : PTm n) (room : Γ ⊢[PRAAx] le one T)
    (hi : Γ ⊢[PRAAx] lt i U) :
    Γ ⊢[PRAAx] word T U (pw (succ T) i) one := by
  have h := letter_range i U hi
  exact word_of_counts _ _ _ _ _
    ((label_power_sum_as_substitution _ _ _ _ h).eqSymm.eqTrans (letter_power _ _))
    (label_counts_total_degree _ _ _ _ h) room

#print axioms word_letter

def letterIndex (d u v k : PTm n) := k * pw (succ d) u + pw (succ d) v
ipra_subst letterIndex

theorem letter_power_degree (d U u k : PTm n)
    (hu : Γ ⊢[PRAAx] lt u U) (room : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] word d U (k * pw (succ d) u) k := by
  ipra_induct_upto k using [subst_word,pw]
  · ipra_rw [zero_mul] using [subst_word]
    exact word_zero _ _
  · ipra_step [ih,hi] with [hu,room] using [subst_word,pw]
    ipra_scope i sh Δ shifting [d,U,u]
    have bound := le_trans hi room
    have last := word_letter d' U' u' (le_trans (Common.one_le_succ _) bound) hu
    ipra_rw [succ_mul,succ_eq_add_one i] using [subst_word]
    exact word_add _ _ _ _ _ _ ih last (le_congr (succ_eq_add_one _) (.eqRefl _) bound)

theorem letter_degree (d U u v k : PTm n)
    (hu : Γ ⊢[PRAAx] lt u U) (hv : Γ ⊢[PRAAx] lt v U)
    (room : Γ ⊢[PRAAx] le (succ k) d) :
    Γ ⊢[PRAAx] word d U (letterIndex d u v k) (succ k) := by
  have first := letter_power_degree d U u k hu (le_trans (le_succ_self _) room)
  have last := word_letter d U v (le_trans (Common.one_le_succ _) room) hv
  ipra_rw [succ_eq_add_one k] using [subst_word]
  exact word_add _ _ _ _ _ _ first last (le_congr (succ_eq_add_one _) (.eqRefl _) room)

#print axioms subst_letterIndex
#print axioms letter_power_degree
#print axioms letter_degree

end LeanProofs.IPRA.Foundations.KroneckerDegrees
