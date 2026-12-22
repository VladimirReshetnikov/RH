import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder

/-! # The least positive exponent whose power of two exceeds the input -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.StrictBinaryLength

open_ipra
open LeanProofs.IPRA.Foundations.DyadicGain (clog_pos)
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength binary_length_correct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The first positive exponent whose power of two strictly exceeds the input. -/
def strictBinaryLength (x : PTm n) : PTm n :=
  binaryLength (two+monus x (succ zero))

ipra_subst strictBinaryLength [GaussianRootSchedule.subst_binaryLength]

/-- Every successful strict binary-length search has a positive exponent. -/
theorem strictBinaryLength_positive (x : PTm n) : Γ ⊢[PRAAx] le one (strictBinaryLength x) :=
  le_congr (.eqRefl _) (GaussianRootScheduleOrder.binary_length_eq_clog _).eqSymm
    (clog_pos (le_add_right two (monus x one)))

/-- The strict binary length is a strict binary bound: `x + 1 ≤ 2 ^ λ(x)`. -/
theorem succ_le_two_pow_strictBinaryLength (x : PTm n) :
    Γ ⊢[PRAAx] le (succ x) (pw two (strictBinaryLength x)) := by
  refine le_trans ?_ (binary_length_correct _).andE₁
  exact le_congr (.eqRefl _) (by ipra_ring) (Common.succ_le_succ (Common.le_add_monus x one))

theorem le_two_pow_strictBinaryLength (x : PTm n) :
    Γ ⊢[PRAAx] le x (pw two (strictBinaryLength x)) :=
  le_trans (le_succ_self _) (succ_le_two_pow_strictBinaryLength _)

theorem le_succ_of_pow {x b : PTm n} (h : Γ ⊢[PRAAx] le x (pw two b)) :
    Γ ⊢[PRAAx] le (strictBinaryLength x) (succ b) := by
  have pos := pw_one_le (Γ := Γ) Common.one_le_two b
  have small : Γ ⊢[PRAAx] le (monus x one) (monus (pw two b) one) :=
    Order.monus_le_of_le_add (le_trans h (Common.le_add_monus _ _))
  apply GaussianRootScheduleOrder.binary_length_le_of_le_pow
  ipra_le! with [small,eq_add_of_le pos,pw_succ (Γ := Γ) two b]

theorem at_power (b : PTm n) :
    Γ ⊢[PRAAx] strictBinaryLength (pw two b) ≐ succ b := by
  apply le_antisymm (le_succ_of_pow (le_refl _))
  refine .orE (lt_or_le b (strictBinaryLength (pw two b))) Prf.hyp0 ?_
  exact not_succ_le_self (pw two b) _
    (le_trans (succ_le_two_pow_strictBinaryLength _) (pw_le_pw_exp Common.one_le_two Prf.hyp0))

#print axioms at_power
#print axioms strictBinaryLength_positive
#print axioms succ_le_two_pow_strictBinaryLength

end LeanProofs.IPRA.Foundations.StrictBinaryLength
