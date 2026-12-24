import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiUnitTranslate

/-! # Removing the Euler factor from the integral coefficient identity

Compare the two levels without a change of coefficients. The positive
exponent supplies the extra factor p in front of the lower error, so
the final error still has the full higher modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open NewtonUnitMatrix (twistFactor parityDelta subst_parityDelta)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e v p c m : PTm n}

def shiftedDelta (N e p v : PTm n) :=
  parityDelta N e (rem (p*v) N) - ZT.ofNat (pw p e) * parityDelta N e v
ipra_subst shiftedDelta [ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat,rem,pw,subst_ap2,subst_parityDelta]

def shiftedError (N m c e p v : PTm n) :=
  translate errors N e (rem (p*v) N) (inputs N (p*m) c e) -
    ZT.ofNat (pw p (pred e)) * translate errors N e v (inputs N m c e)
ipra_subst shiftedError [ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat,rem,pw,subst_ap2,
  subst_translate,subst_inputs]

/-- The formula is valid for arbitrary coprime bases, including composite p. -/
theorem unit_coefficients (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hv : Γ ⊢[PRAAx] lt v N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one)
    (hp : Γ ⊢[PRAAx] le one p) (cop : Γ ⊢[PRAAx] gcd N p ≐ one)
    (hm : Γ ⊢[PRAAx] le one m) (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N)
    (pos : Γ ⊢[PRAAx] le one c) (high : Γ ⊢[PRAAx] gcd c (p*m) ≐ one)
    (low : Γ ⊢[PRAAx] gcd c m ≐ one) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (two * scale N c e) * translate unitFloors N e (rem (p*v) N) (unitData N (p*m) c e p))
      (ZT.ofNat (difference c e * twistFactor N e) * shiftedDelta N e p v +
        ZT.ofNat (two*(p*m)) * shiftedError N m c e p v) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  have upper := coefficients large he (Euler.rem_lt hn (p*v))
    (Euler.cop_rem hn (Euler.cop_mul hn (Gcd.coprime_symm cop) uv))
    (Common.one_le_mul _ _ hp hm) hc pos high
  have lower := coefficients large he hv uv hm hc pos low
  have split := translate_split c e v (le_trans Common.one_le_two hn) hp hm cop
  have pe : Γ ⊢[PRAAx] pw p e ≐ pw p (pred e) * p :=
    (congrAp2 powF (Common.pos_of_one_le he) (.eqRefl p)).eqTrans (pw_succ _ _)
  unfold identity at upper lower
  ipra_lc [shiftedDelta,shiftedError] ZT.toZ_eq upper - 𝔞 (pw p e) * ZT.toZ_eq lower -
    𝔞 (two*scale N c e) * ZT.toZ_eq split -
    2 * 𝔞 m * ZT.toZ Γ (translate errors N e v (inputs N m c e)) * natEq pe

#print axioms subst_shiftedDelta
#print axioms subst_shiftedError
#print axioms unit_coefficients

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
