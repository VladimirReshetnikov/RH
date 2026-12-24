import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitPrimePowerLift
import IPRADerivations.Core.OrderCertificates

/-! # Bounding and reducing a lifted unit

The lift of a reduced residue lies below 2N. Reduction to the larger
residue interval preserves both coprimality and the residue modulo N. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prime_lift_lt {s N : PTm n} (p : PTm n) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] lt (primeLift s N p) (two*N) := by
  have bit := Common.eqb_le_one (Γ := Γ) (rem s p) zero
  unfold primeLift
  ipra_le sl hs + 𝔞 N * sl bit

theorem unit_of_extension {t N m : PTm n} (ut : Γ ⊢[PRAAx] gcd t (N*m) ≐ one) :
    Γ ⊢[PRAAx] gcd t N ≐ one :=
  Gcd.coprime_divisors ut (dvd_refl t) (dvd_of_multiple (.eqRefl _))

theorem reduce_level_unit {N m t : PTm n} (hn : Γ ⊢[PRAAx] le two N)
    (hm : Γ ⊢[PRAAx] le one m) (ut : Γ ⊢[PRAAx] gcd t (N*m) ≐ one) :
    Γ ⊢[PRAAx] lt (rem t (N*m)) (N*m) ⋏ (gcd (rem t (N*m)) (N*m) ≐ one) ⋏
      (rem (rem t (N*m)) N ≐ rem t N) := by
  have large : Γ ⊢[PRAAx] le two (N*m) := by ipra_le sl hn + 𝔞 N * sl hm
  exact .andI (Euler.rem_lt large t) (.andI (Euler.cop_rem large ut)
    (rem_rem_of_dvd (dvd_of_multiple (.eqRefl _))))

theorem reduce_power_unit {N p k t : PTm n} (hn : Γ ⊢[PRAAx] le two N)
    (hp : Γ ⊢[PRAAx] le one p) (ut : Γ ⊢[PRAAx] gcd t (N*pw p k) ≐ one) :
    Γ ⊢[PRAAx] lt (rem t (N*pw p k)) (N*pw p k) ⋏
      (gcd (rem t (N*pw p k)) (N*pw p k) ≐ one) ⋏
      (rem (rem t (N*pw p k)) N ≐ rem t N) :=
  reduce_level_unit hn (pw_one_le hp k) ut

#print axioms prime_lift_lt
#print axioms unit_of_extension
#print axioms reduce_level_unit
#print axioms reduce_power_unit

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
