import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiFloorCoefficients
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonMaskedMoments
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonShiftedPairing
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitLinear
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiFloorPairing

/-! # Pairing the floor difference when p divides the conductor

For a test vector supported on units, the two point masses evaluate
at the original residues 1 and N−1. The error remains an integral
multiple of twice the level. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open NewtonUnitMatrix (weights parityDelta)
open SignedUnitPermutation (moments params subst_params pairing supported dot_units)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m c e p v : PTm n}

def ramifiedErrorRows : ZB := ZB.bundle (k := 4)
  (totalError (var 1) (var 2) (var 3) (var 4) (var 5) (var 0)
    (ramifiedError (var 1) (var 2) (var 3) (var 4) (var 0)))

theorem ramified_error_at (N m c e p v : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (ramifiedErrorRows.val v (unitData N m c e p))
      (totalError N m c e p v (ramifiedError N m c e v)) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 4)
    (totalError (var 1) (var 2) (var 3) (var 4) (var 5) (var 0)
      (ramifiedError (var 1) (var 2) (var 3) (var 4) (var 0))) v ![N,m,c,e,p]
  rw [subst_totalError,subst_ramifiedError] at h
  exact h

def ramifiedRemainder (y : ZB) (N m c e p z : PTm n) :=
  ZB.dot ramifiedErrorRows y N (unitData N m c e p) z
ipra_subst ramifiedRemainder [ZB.subst_dot,subst_unitData]

private theorem ramified_row
    (h : Γ ⊢[PRAAx] formula N m c e p v (parityDelta N e v) (ramifiedError N m c e v)) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (price N c e) * (moments diffRows weights).val v (params N (unitData N m c e p) (pairT N e)))
      (ZT.ofNat (amplitude N c e) * deltaRows.val v (pairT N e) +
        ZT.ofNat (two*m) * ramifiedErrorRows.val v (unitData N m c e p)) := by
  ipra_zlc weight_formula h - 𝔞 (amplitude N c e) * delta_at (Γ := Γ) N e v -
    𝔞 (two*m) * ramified_error_at (Γ := Γ) N m c e p v

theorem ramified_pairing (y : ZB) (z : PTm n) (support : Γ ⊢[PRAAx] supported y N z)
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] le two p) (div : Γ ⊢[PRAAx] dvd p N)
    (hm : Γ ⊢[PRAAx] le one m) (level : Γ ⊢[PRAAx] dvd p m)
    (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N)
    (pos : Γ ⊢[PRAAx] le one c) (unit : Γ ⊢[PRAAx] gcd c m ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (price N c e) * floorPairing y N m c e p z)
      (ZT.ofNat (amplitude N c e) * test y N e z +
        ZT.ofNat (two*m) * ramifiedRemainder y N m c e p z) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  have h := dot_units (moments diffRows weights) deltaRows ramifiedErrorRows y N
    (params N (unitData N m c e p) (pairT N e)) (pairT N e) (unitData N m c e p) z
    (ZT.ofNat (price N c e)) (ZT.ofNat (amplitude N c e)) (ZT.ofNat (two*m)) support (by
      ipra_enter [hv,uv] with [large,he,hp,div,hm,level,hc,pos,unit] using [subst_params,
        subst_unitData,subst_pairT,subst_price,subst_amplitude,ZT.subst_ofNat,↓Gcd.subst_gcd,
        dvd,rem,subst_ap2]
      exact ramified_row (ramified_formula large he hv uv hp div hm level hc pos unit))
  ipra_zlc [floorPairing,pairing,ramifiedRemainder] h + 𝔞 (amplitude N c e) * dot_delta y e z hn

#print axioms ramified_error_at
#print axioms subst_ramifiedRemainder
#print axioms ramified_pairing

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
