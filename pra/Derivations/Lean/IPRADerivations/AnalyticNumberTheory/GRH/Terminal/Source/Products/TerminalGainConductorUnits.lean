import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelPlaceCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ClassOneCount

/-! Lifting the class of one to the actual source conductor preserves
its unit status. The conductor introduces no new prime factor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainConductorUnits

open_ipra
open BehrendOriginalPlaces (coefficient l0)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (fieldExponent placePeriodExponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem divides_conductor (q x : PTm n) (_hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] dvd q (conductor q x) :=
  dvd_of_multiple (.eqRefl _)

/-- The actual field conductor divides an explicit power of the base
modulus, using its dyadic and ternary tower exponents. -/
theorem conductor_divides_power (q x : PTm n)
    (_hq : Γ ⊢[PRAAx] le one q) (six : Γ ⊢[PRAAx] dvd (num 6) q) :
    let s := fieldExponent x
    let e := placePeriodExponent s
    let J := succ e+s
    Γ ⊢[PRAAx] le q (conductor q x) ⋏ dvd (conductor q x) (pw q (succ J)) := by
  intro s e J
  let T := coefficient e*pw two s
  have positive : Γ ⊢[PRAAx] le one T := by ipra_pos using [T,coefficient,l0]
  have factored := FinalLevelPlaceCount.tower_dvd_power q e s J six (le_add_right _ _) (le_add_left _ _)
  exact .andI (le_congr (Common.mul_one_right q) (.eqRefl _) (mul_le_mul_left q positive))
    (dvd_congr ((mul_comm q _).eqTrans (pw_succ q J).eqSymm) (dvd_mul_pair (dvd_refl q) factored))

theorem lift_unit (q x j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (six : Γ ⊢[PRAAx] dvd (num 6) q) :
    Γ ⊢[PRAAx] (rem j q ≐ rem one q) ⟶ gcd j (conductor q x) ≐ one := by
  have range := conductor_divides_power q x (le_trans Common.one_le_two hq) six
  exact ClassOneCount.unit_of_power j q _ _ range.andE₂

#print axioms lift_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainConductorUnits
