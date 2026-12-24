import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPairedRows

/-! # The coefficient identity when p divides N

Every translated unit stays prime to p along its entire progression.
Consequently the filter preserves the adjugate action at the same
level m. Pairing the two opposite translates doubles the point masses. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign subst_sign sign_sq)
open NewtonUnitMatrix (action_linear twistFactor parityDelta parity_delta_reflect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m c e s v p : PTm n}

private theorem ramified_term (m c e : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (uv : Γ ⊢[PRAAx] gcd v N ≐ one) (us : Γ ⊢[PRAAx] gcd s N ≐ one)
    (hp : Γ ⊢[PRAAx] le two p) (div : Γ ⊢[PRAAx] dvd p N) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat one * unitFloors.val (rem (s*v) N) (unitData N m c e p))
      (ZT.ofNat one * floors.val (rem (s*v) N) (inputs N m c e) +
        ZT.ofNat zero * floors.val (rem (s*v) N) (inputs N m c e)) := by
  have h := no_deletions m c e hp div (Euler.cop_rem hn (Euler.cop_mul hn us uv))
  ipra_lc ZT.toZ_eq (unitFloors_at (Γ := Γ) N m c e p (rem (s*v) N)) -
    ZT.toZ_eq (floors_at (Γ := Γ) N m c e (rem (s*v) N)) - natEq h

theorem translate_ramified (m c e : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (uv : Γ ⊢[PRAAx] gcd v N ≐ one) (hp : Γ ⊢[PRAAx] le two p)
    (div : Γ ⊢[PRAAx] dvd p N) :
    Γ ⊢[PRAAx] ZT.eq (translate unitFloors N e v (unitData N m c e p))
      (translate floors N e v (inputs N m c e)) := by
  have h := action_linear (Γ := Γ) unitFloors floors floors N e v v v
    (unitData N m c e p) (inputs N m c e) (inputs N m c e)
    (ZT.ofNat one) (ZT.ofNat one) (ZT.ofNat zero) (by
      ipra_enter [_hs,us] with [hn,uv,hp,div] using [↓Gcd.subst_gcd,subst_unitData,
        subst_inputs,ZT.subst_ofNat,dvd,rem,subst_ap2]
      exact ramified_term _ _ _ hn uv us hp div)
  ipra_zlc [translate] 𝔞 (cofactor N e) * h

theorem ramified_unit_coefficients (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hv : Γ ⊢[PRAAx] lt v N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one)
    (hp : Γ ⊢[PRAAx] le two p) (div : Γ ⊢[PRAAx] dvd p N)
    (hm : Γ ⊢[PRAAx] le one m) (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N)
    (pos : Γ ⊢[PRAAx] le one c) (unit : Γ ⊢[PRAAx] gcd c m ≐ one) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (two * scale N c e) * translate unitFloors N e v (unitData N m c e p))
      (ZT.ofNat (difference c e * twistFactor N e) * parityDelta N e v +
        ZT.ofNat (two*m) * translate errors N e v (inputs N m c e)) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  have h := coefficients large he hv uv hm hc pos unit
  unfold identity at h
  ipra_zlc 𝔞 (two*scale N c e) * translate_ramified m c e hn uv hp div + h

def ramifiedError (N m c e v : PTm n) :=
  translate errors N e v (inputs N m c e) -
    sign e * translate errors N e (monus N v) (inputs N m c e)
ipra_subst ramifiedError [ZT.subst_sub,ZT.subst_mul,subst_sign,subst_translate,subst_inputs]

theorem ramified_coefficients (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hv : Γ ⊢[PRAAx] lt v N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one)
    (hp : Γ ⊢[PRAAx] le two p) (div : Γ ⊢[PRAAx] dvd p N)
    (hm : Γ ⊢[PRAAx] le one m) (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N)
    (pos : Γ ⊢[PRAAx] le one c) (unit : Γ ⊢[PRAAx] gcd c m ≐ one) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (two * scale N c e) * translate pairedFloors N e v (unitData N m c e p))
      (ZT.ofNat (two * difference c e * twistFactor N e) * parityDelta N e v +
        ZT.ofNat (two*m) * ramifiedError N m c e v) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  have ref := UnitReflection.reflected hn hv uv
  have a := ramified_unit_coefficients large he hv uv hp div hm hc pos unit
  have b := ramified_unit_coefficients large he ref.andE₁ ref.andE₂ hp div hm hc pos unit
  ipra_zlc [ramifiedError] 𝔞 (two*scale N c e) * translate_paired m c e p hn hv uv +
    a - ZT.toZ Γ (sign e) * b - 𝔞 (difference c e * twistFactor N e) *
      (ZT.toZ Γ (sign e) * parity_delta_reflect e (le_of_lt hv) -
        ZT.toZ Γ (parityDelta N e v) * sign_sq (Γ := Γ) e)

#print axioms translate_ramified
#print axioms ramified_unit_coefficients
#print axioms subst_ramifiedError
#print axioms ramified_coefficients

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
