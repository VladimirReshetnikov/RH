import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueReflection
import IPRADerivations.Core.OrderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.RetainedCharacterUnitExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedRealCharacterDigits
import IPRADerivations.Core.RewriteTactics

/-! The negative residue is multiplication by the predecessor of the
modulus. Its retained exponent is either zero or exactly a half turn. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaClassReflection

open_ipra
export LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (minus_one_add remainder_multiple reflect_multiply minus_one_remainder_factor minus_one_unit)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (reflected_square)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open GeneratedExponentTables (count rawAt)
open RetainedCharacterUnitExponent (exponent exponent_residue exponent_one exponent_product exponent_lt)
open RawExponentTableProgram (rawDigit totientT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem retained_minus_one_exponent (q o : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    let e := exponent q o (monus q one)
    Γ ⊢[PRAAx] (e ≐ zero) ⋎ (e+e ≐ totientT q) := by
  intro e
  let a := monus q one
  have hu := minus_one_unit q hq
  have hzero : Γ ⊢[PRAAx] rem (e+e) (totientT q) ≐ zero := by
    ipra_rw [← exponent_product q o a a hq ho hu hu, exponent_residue q o (a*a) one (reflected_square q hq),
      exponent_one q o ho]
  exact GeneratedRealCharacterDigits.zero_or_half e (totientT q) (phi_pos hq) (exponent_lt q o a hq ho hu) hzero

/-- The original parity digit is the one used by the actual observation
at minus one, also for the conductor-one packet. -/
theorem native_parity_digit (q o : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] rawDigit (rawAt q o) (totientT q) (monus q one) ≐ succ (exponent q o (monus q one)) := by
  let a := monus q one
  have ha : Γ ⊢[PRAAx] lt a q := by ipra_le! with [minus_one_add q hq]
  have remA := (Division.div_mod_of_lt hq ha).andE₂
  have u := RetainedCharacterUnitExponent.unit_digit q o a hq ho (minus_one_unit q hq)
  unfold RetainedCharacterUnitExponent.digit at u
  ipra_rw [remA] at u
  exact u

#print axioms retained_minus_one_exponent
#print axioms native_parity_digit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaClassReflection
