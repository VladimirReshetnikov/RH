import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPairedCoefficients
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiFloorAction
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiRamified

/-! # Integral floor-difference identities in both residue cases

The same multiplier applies to every unit residue. If p is invertible
modulo N there are two levels. If p divides N the lower sum is absent.
Both identities retain an explicit multiple of twice the modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open NewtonUnitMatrix (twistFactor subst_twistFactor parityDelta)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m c e p v : PTm n}

def totalError (N m c e p v : PTm n) (r : ZT n) :=
  r + ZT.ofNat (scale N c e) * translate errorRows N e v (unitData N m c e p)
ipra_subst totalError [ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat,subst_scale,subst_translate,subst_unitData]

def formula (N m c e p v : PTm n) (z r : ZT n) :=
  ZT.eq (ZT.ofNat (two * scale N c e) * translate diffRows N e v (unitData N m c e p))
    (ZT.ofNat (two * difference c e * twistFactor N e) * z +
      ZT.ofNat (two*m) * totalError N m c e p v r)
ipra_subst formula [ZT.subst_eq,ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat,subst_scale,subst_translate,
  subst_unitData,subst_difference,subst_twistFactor,subst_totalError]

private theorem move_error {z r : ZT n} (hn : Γ ⊢[PRAAx] le one N) (div : Γ ⊢[PRAAx] dvd p m)
    (h : Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (two * scale N c e) * translate pairedFloors N e v (unitData N m c e p))
      (ZT.ofNat (two * difference c e * twistFactor N e) * z + ZT.ofNat (two*m) * r)) :
    Γ ⊢[PRAAx] formula N m c e p v z r := by
  unfold formula
  ipra_zlc [totalError] 𝔞 (two * scale N c e) * translate_difference c e v hn div + h

theorem coprime_formula (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hv : Γ ⊢[PRAAx] lt v N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one)
    (hp : Γ ⊢[PRAAx] le one p) (cop : Γ ⊢[PRAAx] gcd N p ≐ one)
    (hm : Γ ⊢[PRAAx] le one m) (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N)
    (pos : Γ ⊢[PRAAx] le one c) (high : Γ ⊢[PRAAx] gcd c (p*m) ≐ one)
    (low : Γ ⊢[PRAAx] gcd c m ≐ one) :
    Γ ⊢[PRAAx] formula N (p*m) c e p (rem (p*v) N)
      (shiftedDelta N e p v) (pairedError N m c e p v) :=
  move_error (le_trans (by ipra_le 5) large) (dvd_of_multiple (.eqRefl _))
    (paired_coefficients large he hv uv hp cop hm hc pos high low)

theorem ramified_formula (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hv : Γ ⊢[PRAAx] lt v N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one)
    (hp : Γ ⊢[PRAAx] le two p) (div : Γ ⊢[PRAAx] dvd p N)
    (hm : Γ ⊢[PRAAx] le one m) (level : Γ ⊢[PRAAx] dvd p m)
    (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N)
    (pos : Γ ⊢[PRAAx] le one c) (unit : Γ ⊢[PRAAx] gcd c m ≐ one) :
    Γ ⊢[PRAAx] formula N m c e p v (parityDelta N e v) (ramifiedError N m c e v) :=
  move_error (le_trans (by ipra_le 5) large) level
    (ramified_coefficients large he hv uv hp div hm hc pos unit)

#print axioms subst_totalError
#print axioms subst_formula
#print axioms coprime_formula
#print axioms ramified_formula

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
