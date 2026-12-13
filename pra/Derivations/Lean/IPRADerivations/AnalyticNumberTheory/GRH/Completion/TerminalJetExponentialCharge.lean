import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialJet

/-! Price the directional identity at its root component. A direction
determinant may contribute a root exponent R and a rational unit U.
The bound R ≤ I*t allows an arbitrary total deduction t. The exponent
per box after clearing denominators is C−1, namely p at an inert prime
and 1 at a ramified prime. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalPrimeValuation (value nonzero ratio subst_ratio value_multiply)
open SpreadCodedPAdicIntegrality (sDivisible)
open TerminalJetDivisibility (degreeExponent degree_le_exponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def directionIdentity (p D d R w U x y : PTm n) :=
  rationalEq y (multiply (ratio p (quo (d+R) D+w) zero) (multiply U x))
ipra_subst directionIdentity

def weightedEstimate (p D I C d N L w t x : PTm n) :=
  zle (ZT.ofNat (monus C one*d))
    (ZT.ofNat D*(value p x+ZT.ofNat (w+N*L))+ZT.ofNat (I*t))
ipra_subst weightedEstimate [RationalPrimeValuation.subst_value]

theorem unit_price (p D d e R w U x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] nonzero U ⋏ ZT.eq (value p U) (ZT.ofNat zero))
    (hx : Γ ⊢[PRAAx] nonzero x) (hy : Γ ⊢[PRAAx] sDivisible p e y)
    (eq : Γ ⊢[PRAAx] directionIdentity p D d R w U x y) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (D*e)) (ZT.ofNat D*value p x+ZT.ofNat (d+R+D*w)) := by
  have u := value_multiply p U x hp hu.andE₁ hx
  have e := recover _ _ _ _ _ hp u.andE₁ hy eq
  refine PolynomialBisection.zle_congr rfl ?_ (clear_price _ _ _ _ _ _ hd e)
  simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq u.andE₂,ZT.toZ_eq hu.andE₂]
  ipra_close

private theorem positive_scale (p D I C : PTm n) (h : Γ ⊢[PRAAx] scales p D I C) :
    Γ ⊢[PRAAx] le one C := by
  ipra_cases (zero_or_succ C) as [bad,good] with [h]
  · have eq := h.andE₂.andE₁.eqTrans ((congrMul (.eqRefl _) bad).eqTrans (mul_zero _))
    exact lt_zero_absurd _ (le_congr (.eqRefl _) eq h.andE₁)
  · exact Common.one_le_of_pos good

theorem charged_bound (p D I C d N L R w t U x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] scales p D I C)
    (hr : Γ ⊢[PRAAx] le R (I*t))
    (hu : Γ ⊢[PRAAx] nonzero U ⋏ ZT.eq (value p U) (ZT.ofNat zero))
    (hx : Γ ⊢[PRAAx] nonzero x)
    (hy : Γ ⊢[PRAAx] sDivisible p (degreeExponent p L N d) y)
    (eq : Γ ⊢[PRAAx] directionIdentity p D d R w U x y) :
    Γ ⊢[PRAAx] weightedEstimate p D I C d N L w t x := by
  let j := degreeExponent p L N d
  have k := unit_price _ _ _ _ _ _ _ _ _ hp h.andE₁ hu hx hy eq
  have b : Γ ⊢[PRAAx] le (C*d) (D*(j+N*L)) := by
    have e := mul_le_mul_left C (degree_le_exponent p L N d hp.andE₁)
    refine le_congr (.eqRefl _) ?_ e
    ipra_lc -𝔞 (j+N*L)*natEq h.andE₂.andE₁
  have a := eq_add_of_le (positive_scale _ _ _ _ h)
  unfold weightedEstimate
  ipra_zle sl b + zsl k + sl hr with 𝔞 d*natEq a

#print axioms unit_price
#print axioms charged_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential
