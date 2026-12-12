import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelPlaceCount
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPartnerClass

/-! Lifting the class of one to the actual source conductor preserves
its unit status. The conductor introduces no new prime factor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainConductorUnits

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (gcd_dvd' gcd_greatest' dvd_trans' dvd_of_eq' eq_of_dvd' eq_one_of_dvd_one)
open LeanProofs.IPRA.Foundations.ChineseRemainder (gcd_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (coprime_pow)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (gcd_rem)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (gcd_one_left)
open LeanProofs.IPRA.DiophantineNumberTheory.GcdNormalize (congrGcd)
open BehrendOriginalPlaces (coefficient l0)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (fieldExponent placePeriod placePeriodExponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unit_of_divisor (j Q U : PTm n)
    (hj : Γ ⊢[PRAAx] j ≐ succ (pred j)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (div : Γ ⊢[PRAAx] dvd Q U) (unit : Γ ⊢[PRAAx] gcd j U ≐ one) :
    Γ ⊢[PRAAx] gcd j Q ≐ one := by
  have h := gcd_pos (B := Q) hj
  have g := gcd_dvd' (b := Q) hj
  exact eq_one_of_dvd_one h
    (dvd_congr unit (gcd_greatest' h g.andE₁ (dvd_trans' h hQ g.andE₂ div)))

theorem divides_conductor (q x : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] dvd q (conductor q x) :=
  dvd_of_eq' (Common.pos_of_one_le hq) (.eqRefl _)

/-- The actual field conductor divides an explicit power of the base
modulus, using its dyadic and ternary tower exponents. -/
theorem conductor_divides_power (q x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (six : Γ ⊢[PRAAx] dvd (num 6) q) :
    let s := fieldExponent x
    let e := placePeriodExponent s
    let J := succ e+s
    Γ ⊢[PRAAx] le q (conductor q x) ⋏ dvd (conductor q x) (pw q (succ J)) := by
  intro s e J
  let T := coefficient e*pw two s
  let Q := conductor q x
  have positive : Γ ⊢[PRAAx] le one T := by ipra_pos using [T,coefficient,l0]
  have read : Q = q*T := rfl
  have side : Γ ⊢[PRAAx] le q Q := by
    rw [read]
    exact le_congr (Common.mul_one_right q) (.eqRefl _) (mul_le_mul_left q positive)
  have factored := FinalLevelPlaceCount.tower_dvd_power q e s J six (le_add_right _ _) (le_add_left _ _)
  have split := eq_of_dvd' (Common.pos_of_one_le positive) factored
  have proof : Γ ⊢[PRAAx] pw q (succ J) ≐ Q*quo (pw q J) T := (pw_succ q J).eqTrans ((congrMul split (.eqRefl q)).eqTrans
    (by rw [read]; ipra_ring))
  exact .andI side (dvd_of_eq' (Common.pos_of_one_le (le_trans hq side)) proof)

theorem lift_unit (q x j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (six : Γ ⊢[PRAAx] dvd (num 6) q) :
    Γ ⊢[PRAAx] (rem j q ≐ rem one q) ⟶ gcd j (conductor q x) ≐ one := by
  let Q := conductor q x
  have qPos := Common.pos_of_two_le hq
  have range := conductor_divides_power q x (le_trans Common.one_le_two hq) six
  ipra_enter [base] with [hq,qPos,range]
  have jPos : (rem j q ≐ rem one q)::Γ ⊢[PRAAx] j ≐ succ (pred j) := by
    refine .orE (zero_or_succ j) ?_ Prf.hyp0
    ipra_branch atZero with [qPos,hq,base]
    have oneRead := (Division.div_mod_of_lt qPos hq).andE₂
    have zeroRead := (congrAp2 remF atZero (.eqRefl q)).eqTrans (rem_zero q)
    exact succ_ne_zero' _ (oneRead.eqSymm.eqTrans (base.eqSymm.eqTrans zeroRead))
  have unit := (gcd_rem qPos j).eqSymm.eqTrans
    ((congrGcd base (.eqRefl q)).eqTrans ((gcd_rem qPos one).eqTrans (gcd_one_left q)))
  exact unit_of_divisor j Q _ jPos (Common.pos_of_two_le (le_trans hq range.andE₁)) range.andE₂
    (coprime_pow jPos unit _)

#print axioms lift_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainConductorUnits
