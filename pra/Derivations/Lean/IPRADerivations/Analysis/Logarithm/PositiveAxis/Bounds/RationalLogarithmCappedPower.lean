import IPRADerivations.Core.LinearCombination
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmRate
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct

/-! # Logarithm bounds from rational caps

Multiplication adds signed logarithm bounds for nonzero scalars. Raising
a nonzero scalar to a natural power scales the bound by the exponent.
For the ceiling alone, a strictly positive bound on the absolute value
suffices even when the base itself vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalL1 (scalar_abs_represents)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_power)
open RationalAbsoluteProduct (le_abs)
open RationalArgmin (rationalLE denominator_positive transitive)
open RationalArithmetic (multiply order_of_representations)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalGaussianEmbedding (embed embed_multiply exact_bound)
open RationalPrimeValuation (nonzero nonzero_power nonzero_multiply)
open RationalRepresentations (represents_self)
open RationalScalarPowerGaussianEmbedding (power_embedding)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y A B D r : PTm n} {a b : ZT n}

theorem absolute_cap (q : PTm n) :
    Γ ⊢[PRAAx] bounded (embed q) (zabs (numeratorOf q)) (denominatorOf q) :=
  exact_bound (RationalArgmin.denominator_positive q) (represents_self q)

theorem under_multiply (hd : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] under (zabs (numeratorOf x)) (denominatorOf x) D a)
    (hy : Γ ⊢[PRAAx] under (zabs (numeratorOf y)) (denominatorOf y) D b) :
    let q := multiply x y
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D (a+b) :=
  rational_under _ _ _ _ _ (nonzero_multiply (a := x) (b := y) hx.andE₁.andE₁ hy.andE₁.andE₁)
    (bound_congr (embed_multiply x y).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_product _ _ _ _ _ _ hx.andE₁.andE₂ hy.andE₁.andE₂ (absolute_cap x) (absolute_cap y)))
    (product hd hx hy)

theorem power_cap {q U V : PTm n} (k : PTm n) (hv : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] bounded (embed q) U V) :
    Γ ⊢[PRAAx] bounded (embed (scalarPower q k)) (pw U k) (pw V k) :=
  bound_congr (power_embedding q k).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_power _ _ _ _ hv h)

/-- The logarithm of the absolute value of the normalized power is at most `a / D`. -/
def logBound (q S D : PTm n) (a : ZT n) :=
  let r := scalarPower q S
  under (zabs (numeratorOf r)) (denominatorOf r) D a

variable {Δ : List (Fm PTm n)}

theorem log_of_cap (q S U V D : PTm n) (a : ZT n)
    (hd : Δ ⊢[PRAAx] le one D) (hq : Δ ⊢[PRAAx] nonzero q)
    (cap : Δ ⊢[PRAAx] bounded (embed q) U V) (rate : Δ ⊢[PRAAx] under U V D a) :
    Δ ⊢[PRAAx] logBound q S D (ZT.ofNat S*a) :=
  rational_under _ _ _ _ _ (nonzero_power S hq) (power_cap S rate.andE₁.andE₂ cap) (power S hd rate)

theorem under_scalar_power (k : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] under (zabs (numeratorOf x)) (denominatorOf x) D a) :
    let q := scalarPower x k
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D (ZT.ofNat k*a) :=
  log_of_cap x k _ _ _ _ hd hx.andE₁.andE₁ (absolute_cap x) hx

theorem log_of_factors (q z S U V X Y D : PTm n) (a b : ZT n)
    (hd : Δ ⊢[PRAAx] le one D) (hq : Δ ⊢[PRAAx] nonzero q) (hz : Δ ⊢[PRAAx] nonzero z)
    (cq : Δ ⊢[PRAAx] bounded (embed q) U V) (cz : Δ ⊢[PRAAx] bounded (embed z) X Y)
    (pq : Δ ⊢[PRAAx] under U V D a) (pz : Δ ⊢[PRAAx] under X Y D b) :
    Δ ⊢[PRAAx] logBound (multiply q z) S D (ZT.ofNat S*(a+b)) :=
  under_scalar_power S hd (under_multiply hd
    (rational_under q U V D a hq cq pq) (rational_under z X Y D b hz cz pz))

theorem replicated_log_of_cap (q U V D J P h : PTm n) (arch : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (hq : Γ ⊢[PRAAx] nonzero q)
    (cap : Γ ⊢[PRAAx] bounded (embed q) U V)
    (rate : Γ ⊢[PRAAx] under U V D (ZT.ofNat h*arch)) :
    Γ ⊢[PRAAx] logBound q (J*P) D (ZT.ofNat (J*P*h)*arch) := by
  have e := log_of_cap q (J*P) U V D _ hd hq cap rate
  exact under_weaken hd e (by ipra_zle 0)

theorem scalar_ceiling (hd : Γ ⊢[PRAAx] le one D)
    (bound : Γ ⊢[PRAAx] bounded (embed x) A B)
    (h : Γ ⊢[PRAAx] under A B D a) :
    Γ ⊢[PRAAx] rationalLE x (normalize (ZT.ofNat (top D a)) (bottom D a)) := by
  have y := (paid D a hd).andE₁.andE₂
  have cmp := RationalEmbeddedBound.cross_bound x A B _ _ h.andE₁.andE₂ bound (fits _ _ _ _ hd h)
  refine transitive (le_abs x) (order_of_representations _ _ _ _ _ _
    (scalar_abs_represents x _ _ (represents_self x))
    (normalize_preserves_value _ _ y) (denominator_positive x) y ?_)
  ipra_zle sl cmp

theorem power_ceiling (hd : Γ ⊢[PRAAx] le one D)
    (bound : Γ ⊢[PRAAx] bounded (embed x) A B)
    (h : Γ ⊢[PRAAx] under A B D a)
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat r*a) b) :
    Γ ⊢[PRAAx] rationalLE (scalarPower x r)
      (normalize (ZT.ofNat (top D b)) (bottom D b)) :=
  scalar_ceiling hd (power_cap r h.andE₁.andE₂ bound) (under_weaken hd (power r hd h) fit)

#print axioms absolute_cap
#print axioms under_multiply
#print axioms power_cap
#print axioms log_of_cap
#print axioms under_scalar_power
#print axioms log_of_factors
#print axioms replicated_log_of_cap
#print axioms scalar_ceiling
#print axioms power_ceiling

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
