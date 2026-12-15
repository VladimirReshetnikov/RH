import IPRADerivations.Algebra.PolynomialWords.QuadraticIrreducible
import IPRADerivations.Foundations.NumeralArithmetic
import IPRADerivations.Foundations.LabelledInvariant
import Mathlib.Data.ZMod.Basic

/-! # Certify a rootless quadratic at a fixed modulus

The nonsquare condition in the residue ring excludes each candidate
in the bounded numeral split. The modulus need not be prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Algebra.PolynomialWords

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_addition num_mul shift_num not_dvd_num)
open LeanProofs.IPRA.Foundations.LabelledInvariant (num_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem noRoot_numeral {p c : ℕ} (hp : 0 < p) (miss : ¬ IsSquare (-(c : ZMod p))) :
    Γ ⊢[PRAAx] noRoot (num p : PTm n) (num c) := by
  unfold noRoot
  simp only [shift_num]
  ipra_enter [hi,eq]
  refine num_cases p hi (fun j _ => ?_)
  have nonzero : (j*j+c) % p ≠ 0 := by
    intro h
    have eq' : ((j*j+c : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h)
    rw [Nat.cast_add, Nat.cast_mul] at eq'
    exact miss ⟨j, (eq_neg_of_add_eq_zero_left eq').symm⟩
  ipra_branch e with [eq]
  ipra_rw [e, Common.pw_two, num_mul, num_addition] at eq using [rem]
  exact not_dvd_num _ _ hp nonzero (.eqRefl _) eq

#print axioms noRoot_numeral

end LeanProofs.IPRA.Algebra.PolynomialWords
