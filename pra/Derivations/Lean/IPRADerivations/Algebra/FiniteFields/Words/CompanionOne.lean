import IPRADerivations.Algebra.FiniteFields.Words.MatrixChart

/-! # The linear polynomial X − 1 and its companion -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open WordField
open WordField.Annihilator (point room)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle (unit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

theorem linear_one (hp : Γ ⊢[PRAAx] le one (ap1 primeCode p)) :
    Γ ⊢[PRAAx] valid p one (monus p one) := by
  have a := (prime_of_test hp).andE₁
  have b := pred_word_lt (le_trans Common.one_le_two a)
  exact .andI hp (.andI (le_refl _) (.andI (lt_congr (.eqRefl _) (pw_one_eq _).eqSymm b) (irred_one _ _)))

theorem point_one (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] point p one (monus p one) ≐ one := by
  have a := le_trans Common.one_le_two hp
  exact (res_x hp (pred_word_lt a) (room one)).eqTrans
    ((congrAp2 remF (Common.monus_monus_of_le a) (.eqRefl _)).eqTrans
      (Division.div_mod_of_lt (Common.pos_of_two_le hp) hp).andE₂)

theorem companion_one (hp : Γ ⊢[PRAAx] le one (ap1 primeCode p)) :
    Γ ⊢[PRAAx] companionMatrix p one (monus p one) ≐ unit p one := by
  unfold companionMatrix
  ipra_rw [point_one (prime_of_test hp).andE₁] using [subst_multiplicationMatrix]
  exact matrix_one (linear_one hp)

#print axioms companion_one

end LeanProofs.IPRA.Algebra.FiniteFields
