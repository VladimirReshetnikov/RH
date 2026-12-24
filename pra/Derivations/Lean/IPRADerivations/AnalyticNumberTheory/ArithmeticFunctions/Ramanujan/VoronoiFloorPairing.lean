import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonMaskedMoments
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiFloorCoefficients

/-! # Pairing the integral Voronoi identity with signed arrays

Use the masked action without its scalar cofactor inside the pairing.
The same price and amplitude can then be used at each residue and for
the complete sum. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open NewtonUnitMatrix (weights weight_action twistFactor subst_twistFactor)
open SignedUnitPermutation (pairing subst_pairing params moments)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def price (N c e : PTm n) := two * scale N c e * cofactor N e
ipra_subst price [subst_scale,subst_cofactor]

def amplitude (N c e : PTm n) := two * difference c e * twistFactor N e
ipra_subst amplitude [subst_difference,subst_twistFactor]

def floorPairing (y : ZB) (N m c e p z : PTm n) :=
  pairing diffRows weights y N (unitData N m c e p) (pairT N e) z
ipra_subst floorPairing [subst_pairing,subst_unitData,subst_pairT]

theorem weight_formula {N m c e p v : PTm n} {d r : ZT n}
    (h : Γ ⊢[PRAAx] formula N m c e p v d r) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (price N c e) *
      (moments diffRows weights).val v (params N (unitData N m c e p) (pairT N e)))
      (ZT.ofNat (amplitude N c e) * d + ZT.ofNat (two*m) * totalError N m c e p v r) := by
  unfold formula at h
  ipra_zlc [price,amplitude,translate] 𝔞 (price N c e) *
    weight_action (Γ := Γ) diffRows N e (unitData N m c e p) v + h

#print axioms subst_price
#print axioms subst_amplitude
#print axioms subst_floorPairing
#print axioms weight_formula

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
