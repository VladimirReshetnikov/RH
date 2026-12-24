import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPairedRows

/-! # The paired coefficient identity at the higher level

Subtract the reflected formula with sign (−1)^e. Both point masses
on the right have the opposite parity, so this doubles their total.
The combined remainder retains the factor 2pm. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign subst_sign sign_sq)
open NewtonUnitMatrix (twistFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e v p c m : PTm n}

def pairedError (N m c e p v : PTm n) :=
  shiftedError N m c e p v - sign e * shiftedError N m c e p (monus N v)
ipra_subst pairedError [ZT.subst_sub,ZT.subst_mul,subst_shiftedError,subst_sign]

private theorem flip_translate (m c e : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (hv : Γ ⊢[PRAAx] lt v N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one)
    (up : Γ ⊢[PRAAx] gcd p N ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (translate pairedFloors N e (rem (p*v) N) (unitData N m c e p))
      (translate unitFloors N e (rem (p*v) N) (unitData N m c e p) -
        sign e * translate unitFloors N e (rem (p*monus N v) N) (unitData N m c e p)) := by
  ipra_rw [UnitReflection.product_right hn hv uv up] using
    [subst_translate,ZT.subst_eq,ZT.subst_sub,ZT.subst_mul]
  exact translate_paired m c e p hn (Euler.rem_lt hn _) (Euler.cop_rem hn (Euler.cop_mul hn up uv))

theorem paired_coefficients (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hv : Γ ⊢[PRAAx] lt v N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one)
    (hp : Γ ⊢[PRAAx] le one p) (cop : Γ ⊢[PRAAx] gcd N p ≐ one)
    (hm : Γ ⊢[PRAAx] le one m) (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N)
    (pos : Γ ⊢[PRAAx] le one c) (high : Γ ⊢[PRAAx] gcd c (p*m) ≐ one)
    (low : Γ ⊢[PRAAx] gcd c m ≐ one) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (two * scale N c e) * translate pairedFloors N e (rem (p*v) N) (unitData N (p*m) c e p))
      (ZT.ofNat (two * difference c e * twistFactor N e) * shiftedDelta N e p v +
        ZT.ofNat (two*(p*m)) * pairedError N m c e p v) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  have up := Gcd.coprime_symm cop
  have ref := UnitReflection.reflected hn hv uv
  have a := unit_coefficients large he hv uv hp cop hm hc pos high low
  have b := unit_coefficients large he ref.andE₁ ref.andE₂ hp cop hm hc pos high low
  ipra_zlc [pairedError] 𝔞 (two*scale N c e) * flip_translate (p*m) c e hn hv uv up +
    a - ZT.toZ Γ (sign e) * b - 𝔞 (difference c e * twistFactor N e) *
      (ZT.toZ Γ (sign e) * shifted_delta_reflect e hn hv uv up -
        ZT.toZ Γ (shiftedDelta N e p v) * sign_sq (Γ := Γ) e)

#print axioms subst_pairedError
#print axioms paired_coefficients

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
