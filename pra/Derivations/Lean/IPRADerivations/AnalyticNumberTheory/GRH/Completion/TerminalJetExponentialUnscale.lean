import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialTruncation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality

/-! Extract the original coefficient price from the T^(k mod D)
component of the rescaled normal form. A further factor p^w can
account for the row charges in a directional substitution. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (denominator_valuation_zero)
open RationalPrimeValuation (value nonzero ratio subst_ratio value_multiply value_ratio congr_value)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_zero_exp)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem divisible_lower (p e y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hy : Γ ⊢[PRAAx] nonzero y) (h : Γ ⊢[PRAAx] sDivisible p e y) :
    Γ ⊢[PRAAx] zle (ZT.ofNat e) (value p y) := by
  have d := denominator_valuation_zero _ _ hp h.andE₁
  have l := ValuationAdd.le_val_of_dvd hp.andE₁ (Common.pos_of_one_le hy) h.andE₂
  exact le_congr ((congrAdd (.eqRefl _) d).eqTrans (add_zero _)).eqSymm (add_zero _).eqSymm l

theorem recover (p e j x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] nonzero x) (h : Γ ⊢[PRAAx] sDivisible p e y)
    (eq : Γ ⊢[PRAAx] rationalEq y (multiply (ratio p j zero) x)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat e) (value p x+ZT.ofNat j) := by
  have v := value_ratio p j zero hp
  have a := value_multiply _ _ _ hp v.andE₁ hx
  have b := congr_value _ _ _ hp a.andE₁ eq
  refine PolynomialBisection.zle_congr rfl ?_ (divisible_lower _ _ _ hp b.andE₁ h)
  rw [ZT.toZ_eq b.andE₂,ZT.toZ_eq a.andE₂,ZT.toZ_add,ZT.toZ_eq v.andE₂,ZT.toZ_add]
  exact _root_.add_comm _ _

theorem clear_price (p D k w e x : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat e) (value p x+ZT.ofNat (quo k D+w))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (D*e)) (ZT.ofNat D*value p x+ZT.ofNat (k+D*w)) := by
  have l := Division.mul_quo_le (x := k) (Common.pos_of_one_le hd)
  ipra_zle 𝔞 D*zsl h + sl l

def matchesComponent (p D I W A N k w x : PTm n) :=
  rationalEq (series p D I W A N k (rem k D) (succ k))
    (multiply (ratio p (quo k D+w) zero) x)
ipra_subst matchesComponent

theorem recover_component (p D I C W A N k w x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] scales p D I C)
    (hw : Γ ⊢[PRAAx] coefficients p W (succ N))
    (ha : Γ ⊢[PRAAx] coefficients p A (succ N))
    (eq : Γ ⊢[PRAAx] matchesComponent p D I W A N k w x)
    (hx : Γ ⊢[PRAAx] nonzero x) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p x+ZT.ofNat (quo k D+w)) :=
  recover _ _ _ _ _ hp hx (sDivisible_zero_exp (series_integral _ _ _ _ _ _ _ _ _ _ hp h hw ha)) eq

theorem coefficient_bound (p D I C W A N k x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] scales p D I C)
    (hw : Γ ⊢[PRAAx] coefficients p W (succ N))
    (ha : Γ ⊢[PRAAx] coefficients p A (succ N))
    (eq : Γ ⊢[PRAAx] matchesComponent p D I W A N k zero x)
    (hx : Γ ⊢[PRAAx] nonzero x) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat (quo k D))) (value p x) := by
  have r := recover_component p D I C W A N k zero x hp h hw ha eq hx
  ipra_zle zsl r

#print axioms recover
#print axioms clear_price
#print axioms recover_component
#print axioms coefficient_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential
