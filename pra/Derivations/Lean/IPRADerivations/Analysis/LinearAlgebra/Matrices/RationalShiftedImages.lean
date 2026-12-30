import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCoefficientCost
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSignedMatrixScale

/-! # Transfer a signed clearing exponent through coefficient maps

If the maps have entry orders at least w and the source columns after a
change have orders at least e, that change works at every level s ≤ w + e.
Taking an optimal change for the source bounds the least coefficient cost. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalDivision (rationalEq_refl)
open RationalIntegralColumns (weightedTail weightedRow)
open RationalLocalInversion (integral_scale_at)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_congr_matEq wellFormedRect_scaleMat)
open RationalLocalOptimalCarry (optCarryMat_integral optCarryMat_det_val optCarryMat_clears optCarryCost)
open RationalMatrixValuation (bound_of_scaled_integral integral_of_scaled_bound bound_mono)
open RationalPrimeValuation (ratio subst_ratio)
open RationalMatrixAlgebra
open RationalWeightedLocal (subst_weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A E W B L h k r d : PTm n}

theorem shifted_image (w e s : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] zle s (w+e))
    (map : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p w.neg w.pos) E h L) h L)
    (eq : Γ ⊢[PRAAx] matEq A (matMul E W h L k) h k)
    (basis : Γ ⊢[PRAAx] integralRect p
      (scaleMat (ratio p e.neg e.pos) (matMul W B L k r) L r) L r) :
    Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p s.neg s.pos) (matMul A B h k r) h r) h r := by
  have im := RationalMatrixValuation.product hp (bound_of_scaled_integral (s := w) hp map)
    (bound_of_scaled_integral (s := e) hp basis)
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (scaleMat_congr_matEq (rationalEq_refl _)
      (matEq_trans (matMul_congr_left B h k r eq) (matMul_assoc E W B h L k r)))
    (integral_of_scaled_bound hp (bound_mono hs im))

theorem shifted_images (w e s : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] zle s (w+e))
    (maps : Γ ⊢[PRAAx] sliceMaps p (ratio p w.neg w.pos) A E W h L k d)
    (basis : Γ ⊢[PRAAx] integralRect p
      (scaleMat (ratio p e.neg e.pos) (matMul W B L k r) L r) L r) :
    Γ ⊢[PRAAx] weightedTail p (ratio p s.neg s.pos) (changeTable A B h k r d) h zero r d := by
  change Γ ⊢[PRAAx] le (s.pos+(w.neg+e.neg)) (w.pos+e.pos+s.neg) at hs
  unfold weightedTail weightedRow RationalWeightedLocal.coefficients
  ipra_enter [hi,hj,_low,hu] with [hp,hs,maps,basis] using [subst_prime,subst_sliceMaps,
    subst_integralRect,subst_matMul,subst_weighted,subst_entry,subst_cell,subst_changeTable,
    subst_ratio,subst_scaleMat]
  let sh (x : PTm n) := Syn.shift (Syn.shift (Syn.shift x))
  ipra_rcases sliceMaps_at maps hu as ⟨map,eq⟩
  have im := shifted_image ⟨sh w.pos,sh w.neg⟩ ⟨sh e.pos,sh e.neg⟩ ⟨sh s.pos,sh s.neg⟩
    hp hs map eq basis
  exact RationalWeightedLocal.congr _ (.eqRefl _) (changeTable_at _ _ _ hi hj hu)
    (integral_scale_at im hi hj)

theorem cost_shift (A h k d : PTm n) (w e s : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] zle s (w+e))
    (maps : Γ ⊢[PRAAx] sliceMaps p (ratio p w.neg w.pos) A E W h L k d) :
    Γ ⊢[PRAAx] le (coefficientCost A h k d s p) (optCarryCost p W L k e) := by
  have det := optCarryMat_det_val p W L k e hp
  have col := shifted_images w e s hp hs maps (optCarryMat_clears p W L k e hp)
  have cmp := coefficient_minimum A h k d s _ hp (optCarryMat_integral p W L k e hp) det.andE₁ col
  exact ZT.le_of_ofNat_le (PolynomialBisection.zle_congr rfl (ZT.toZ_eq det.andE₂) cmp)

#print axioms shifted_image
#print axioms shifted_images
#print axioms cost_shift

end LeanProofs.IPRA.Analysis.RationalGraphColumns
