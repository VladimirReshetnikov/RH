import IPRADerivations.Algebra.FiniteSeries.QuadraticIntegration
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.RamifiedLogBound

/-! # Ramified logarithmic coefficients

For I = p−1, the inner and outer degrees are 1+rI and 2+(r+s)I.
The quotient of the first inverse coefficient uses one extra ρ
when s = 1. The resulting weights cover r = 0 as well. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Valuation (val)
open LogWeight

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def ramifiedInner (p h F R S ρ U V r χ : PTm n) :=
  quadraticInner p h F R S ρ U V (succ r) (one+r*pred p) χ
omit [Coefficients] in
ipra_subst ramifiedInner [subst_quadraticInner]

def ramifiedDifferential (p h F R S ρ s ω : PTm n) :=
  let q := pw p h
  coeffMul q F R S (coeffPower q F R S ρ (s+eqb s one)) ω
omit [Coefficients] in
ipra_subst ramifiedDifferential [pw,subst_eqb]

def ramifiedOuter (p h F R S ρ U V r s χ ω : PTm n) :=
  let I := pred p
  quadraticOuter p h F R S ρ U V (succ r) (s+eqb s one) (one+r*I) (two+(r+s)*I) χ ω
omit [Coefficients] in
ipra_subst ramifiedOuter [subst_quadraticOuter,subst_eqb]

variable [ModularCoefficients]

theorem ramified_inner_row (p h F R S ρ U V r χ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hh : Γ ⊢[PRAAx] le one h) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (root : Γ ⊢[PRAAx] coeffPower (pw p h) F R S ρ two ≐ coeffScale (pw p h) F p U)
    (inv : let q := pw p h
      Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S) :
    let q := pw p h
    let mul := coeffMul q F R S
    let k := one+r*pred p
    let A := ramifiedInner p h F R S ρ U V r χ
    Γ ⊢[PRAAx] mul ρ (coeffScale q F k A) ≐
      coeffScale q F p (mul (coeffPower q F R S ρ r) χ) :=
  quadratic_inner_row _ _ _ _ _ _ _ _ _ _ _ hp hh hF hR root inv
    (le_add_right _ _) (ramified_inner_val p r h3)

theorem ramified_outer_row (p h F R S ρ U V r s χ ω : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hh : Γ ⊢[PRAAx] le one h) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (root : Γ ⊢[PRAAx] coeffPower (pw p h) F R S ρ two ≐ coeffScale (pw p h) F p U) :
    let q := pw p h
    let j := two+(r+s)*pred p
    let H := ramifiedOuter p h F R S ρ U V r s χ ω
    Γ ⊢[PRAAx] coeffScale q F j H ≐ coeffMul q F R S
      (ramifiedInner p h F R S ρ U V r χ) (ramifiedDifferential p h F R S ρ s ω) := by
  have hk : Γ ⊢[PRAAx] le one (one+r*pred p) := le_add_right _ _
  have hj : Γ ⊢[PRAAx] le one (two+(r+s)*pred p) := le_trans Common.one_le_two (le_add_right _ _)
  have prod := ValuationMul.val_mul hp (Common.pos_of_one_le hk) (Common.pos_of_one_le hj)
  refine quadratic_outer_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hh hF hR root hj
    (ramified_inner_val p r h3) ?_
  exact le_congr (congrMul (.eqRefl _) prod) (by ipra_ring) (ramified_log_val_all p r s hp h3)

#print axioms ramified_inner_row
#print axioms ramified_outer_row

end LeanProofs.IPRA.Algebra.FiniteSeries
