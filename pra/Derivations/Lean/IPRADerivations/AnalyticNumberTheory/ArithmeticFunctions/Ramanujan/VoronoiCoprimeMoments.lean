import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiFloorPairing
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonShiftedPairing
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitLinear

/-! # Pairing the floor difference at two coprime levels

Test the coefficient at [pv] against y([pv]). In the sum the change of
variable cancels the translation on the left and at the upper level.
Only the lower point mass retains the translation. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open NewtonUnitMatrix (weights)
open SignedUnitPermutation (moments params subst_params pairing supported dot_units
  pull pull_at pull_supported pull_dot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m c e p v : PTm n}

def coprimeError (N m c e p v : PTm n) :=
  totalError N (p*m) c e p (rem (p*v) N) (pairedError N m c e p v)
ipra_subst coprimeError [subst_totalError,subst_pairedError,rem,subst_ap2]

def coprimeErrorRows : ZB := ZB.bundle (k := 4)
  (coprimeError (var 1) (var 2) (var 3) (var 4) (var 5) (var 0))

theorem coprime_error_at (N m c e p v : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (coprimeErrorRows.val v (unitData N m c e p)) (coprimeError N m c e p v) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 4)
    (coprimeError (var 1) (var 2) (var 3) (var 4) (var 5) (var 0)) v ![N,m,c,e,p]
  rw [subst_coprimeError] at h
  exact h

def coprimeRemainder (y : ZB) (N m c e p z : PTm n) :=
  ZB.dot coprimeErrorRows (pull y) N (unitData N m c e p) (params N p z)
ipra_subst coprimeRemainder [ZB.subst_dot,subst_unitData,subst_params]

private theorem coprime_row
    (h : Γ ⊢[PRAAx] formula N (p*m) c e p (rem (p*v) N)
      (shiftedDelta N e p v) (pairedError N m c e p v)) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (price N c e) *
      (pull (moments diffRows weights)).val v
        (params N p (params N (unitData N (p*m) c e p) (pairT N e))))
      (ZT.ofNat (amplitude N c e) * shiftedRows.val v (params N p e) +
        ZT.ofNat (two*(p*m)) * coprimeErrorRows.val v (unitData N m c e p)) := by
  ipra_zlc [coprimeError] 𝔞 (price N c e) * pull_at (Γ := Γ) (moments diffRows weights) N p
    (params N (unitData N (p*m) c e p) (pairT N e)) v + weight_formula h -
    𝔞 (amplitude N c e) * shifted_at (Γ := Γ) N e p v -
    𝔞 (two*(p*m)) * coprime_error_at (Γ := Γ) N m c e p v

theorem coprime_pairing (y : ZB) (z : PTm n) (support : Γ ⊢[PRAAx] supported y N z)
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] le one p) (cop : Γ ⊢[PRAAx] gcd N p ≐ one)
    (hm : Γ ⊢[PRAAx] le one m) (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N)
    (pos : Γ ⊢[PRAAx] le one c) (high : Γ ⊢[PRAAx] gcd c (p*m) ≐ one)
    (low : Γ ⊢[PRAAx] gcd c m ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (price N c e) * floorPairing y N (p*m) c e p z)
      (ZT.ofNat (amplitude N c e) *
        (test y N e z - ZT.ofNat (pw p e) * test (pull y) N e (params N p z)) +
        ZT.ofNat (two*(p*m)) * coprimeRemainder y N m c e p z) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  have nz := le_trans Common.one_le_two hn
  have up := Gcd.coprime_symm cop
  have h := dot_units (pull (moments diffRows weights)) shiftedRows coprimeErrorRows (pull y) N
    (params N p (params N (unitData N (p*m) c e p) (pairT N e))) (params N p e)
    (unitData N m c e p) (params N p z)
    (ZT.ofNat (price N c e)) (ZT.ofNat (amplitude N c e)) (ZT.ofNat (two*(p*m)))
    (pull_supported y z p nz support) (by
      ipra_enter [hv,uv] with [large,he,hp,cop,hm,hc,pos,high,low] using [subst_params,
        subst_unitData,subst_pairT,subst_price,subst_amplitude,ZT.subst_ofNat,↓Gcd.subst_gcd,
        rem,subst_ap2]
      exact coprime_row (coprime_formula large he hv uv hp cop hm hc pos high low))
  have restore := pull_dot (moments diffRows weights) y
    (params N (unitData N (p*m) c e p) (pairT N e)) z nz up
  ipra_zlc [floorPairing,pairing,coprimeRemainder] h - 𝔞 (price N c e) * restore +
    𝔞 (amplitude N c e) * dot_shifted y e z hn up

#print axioms subst_coprimeError
#print axioms coprime_error_at
#print axioms subst_coprimeRemainder
#print axioms coprime_pairing

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
