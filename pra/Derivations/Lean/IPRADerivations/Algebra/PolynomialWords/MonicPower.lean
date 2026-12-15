import IPRADerivations.Algebra.PolynomialWords.DivUnique
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt
import IPRADerivations.Foundations.SequenceComposition

/-! Reduced products of individual powers modulo a monic polynomial. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicTensor

open_ipra exports
open LeanProofs.IPRA.Foundations.SequenceComposition (add_lt_left)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_lt_exp)

set_option autoImplicit false
set_option maxHeartbeats 420000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The lower `d` coefficients of the monic relation are supplied
by `F`; its leading coefficient is 1. -/
def monicPowerWord (q d F i j : PTm k) : PTm k :=
  remAt q d d F (pw q (i+j)) d

@[simp] theorem subst_monicPowerWord {m : ℕ} (σ : Fin k → PTm m) (q d F i j : PTm k) :
    Syn.subst σ (monicPowerWord q d F i j) =
      monicPowerWord (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ F) (Syn.subst σ i) (Syn.subst σ j) := by
  unfold monicPowerWord
  rw [subst_remAt]
  simp only [pw, subst_ap2, PTm.subst_add]

/-- A product of two live power-basis elements has a reduced word at
exactly the original basis width. -/
theorem monic_power_word_lt (q d F i j : PTm k) (hq : Γ ⊢[PRAAx] le two q)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] lt (monicPowerWord q d F i j) (pw q d) := by
  have first : Γ ⊢[PRAAx] lt (i+j) (d+j) := by
    refine lt_congr (add_comm j i) (add_comm j d) ?_
    exact add_lt_left j hi
  have exponents := lt_of_lt_of_le first (le_of_lt (add_lt_left d hj))
  exact rem_lt_low q d d F (pw q (i+j)) (le_trans le_one_two hq) (pw_lt_exp hq exponents)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicTensor
