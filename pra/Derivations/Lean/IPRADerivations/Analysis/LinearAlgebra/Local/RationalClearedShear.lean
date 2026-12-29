import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearArrows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTransitionDepth

/-! # Clearing an isomorphism across a fractional shear

Multiplying both arrows by p^a clears their denominators. Their
products are p^(2a) times the identity, so a single comparison of
the two projectors controls the lower corners in both directions. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat)
open RationalIndependentColumns (complement)
open RationalLocalEigenvalueCount (integral_scalarOfNat)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scalarMat integralRect_scaleMat wellFormedRect_scaleMat)
open RationalMatrixValuation
open RationalRadicalConjugacy (shear)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a e k m b r c t A A' B C D U X Y Z V G F z : PTm n}

def clearPower (p a A m : PTm n) := scaleMat (natCode (pw p a)) A m m

ipra_subst clearPower [subst_scaleMat,subst_natCode,subst_ap2]

theorem clearPower_product (p a : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul G F m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (clearPower p a G m) (clearPower p a F m) m m m)
      (scalarMat (natCode (pw p a * pw p a)) m) m m := by
  unfold clearPower
  refine matEq_trans ?_ (matEq_trans (nat_scale_mul (pw p a) (pw p a) (identityMat m) m m) ?_)
  · ipra_mat_expr [h]
  · ipra_mat_expr

theorem cleared_shear_integral (a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (iu : Γ ⊢[PRAAx] integralRect p U r m)
    (iz : Γ ⊢[PRAAx] integralRect p z b r)
    (ig : Γ ⊢[PRAAx] integralRect p G m m) (iF : Γ ⊢[PRAAx] integralRect p F m m) :
    let M := fractionalMove p a B U z m b r
    let S := clearPower p a (matMul (complement M m) G m m m) m
    let T := clearPower p a (matMul F (shear M m) m m m) m
    Γ ⊢[PRAAx] integralRect p S m m ⋏ integralRect p T m m := by
  intro M S T
  have ie := integralRect_matMul _ _ _ _ _ _ hp (integralRect_matMul _ _ _ _ _ _ hp ib iz) iu
  have hm := of_equal hp (clear_fractionalMove a B U z m b r hp) (of_integral hp ie)
  have hi := of_integral hp (integralRect_scaleMat _ _ _ _ _ hp (integral_scalarOfNat p (pw p a) hp)
    (integralRect_identityMat p m hp))
  unfold S T clearPower
  refine .andI (integral_of_bound hp (wellFormedRect_scaleMat _ _ _ _)
    (of_equal hp ?_ (integral_right hp (difference hp hi hm) ig)))
    (integral_of_bound hp (wellFormedRect_scaleMat _ _ _ _)
      (of_equal hp ?_ (integral_left hp iF (sum_bound hp hi hm))))
  · exact matEq_trans (matEq_symm (RationalMatrixScaling.scaleMat_mul_right _ _ _ _ _ _))
      (matMul_congr_left G m m m (RationalMatrixTraceAndProjectors.scaleMat_sub _ _ _ _ _))
  · exact matEq_trans (matEq_symm (RationalMatrixScaling.scaleMat_mul_left _ _ _ _ _ _))
      (matMul_congr_right F m m m (RationalMatrixDistributivity.scaleMat_add _ _ _ _ _))

theorem cleared_shear_inverse (p a z : PTm n)
    (ub : Γ ⊢[PRAAx] matEq (matMul U B r m b) (zeroMat r b) r b)
    (gf : Γ ⊢[PRAAx] matEq (matMul G F m m m) (identityMat m) m m)
    (fg : Γ ⊢[PRAAx] matEq (matMul F G m m m) (identityMat m) m m) :
    let M := fractionalMove p a B U z m b r
    let S := clearPower p a (matMul (complement M m) G m m m) m
    let T := clearPower p a (matMul F (shear M m) m m m) m
    let H := scalarMat (natCode (pw p a * pw p a)) m
    Γ ⊢[PRAAx] matEq (matMul S T m m m) H m m ⋏ matEq (matMul T S m m m) H m m := by
  intro M S T H
  have inv := fractionalMove_inverse p a z ub
  unfold S T H
  refine .andI (clearPower_product p a ?_) (clearPower_product p a ?_)
  · ipra_mat_mul [gf,inv.andE₁]
  · ipra_mat_mul [inv.andE₂,fg]

theorem cleared_shear_respects (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le (a+(a+(a+a))) e)
    (x : Γ ⊢[PRAAx] plane p e k A m b r B C D U)
    (y : Γ ⊢[PRAAx] plane p e k A' m c t X Y Z V)
    (iz : Γ ⊢[PRAAx] integralRect p z b r)
    (ig : Γ ⊢[PRAAx] integralRect p G m m) (iF : Γ ⊢[PRAAx] integralRect p F m m)
    (gf : Γ ⊢[PRAAx] matEq (matMul G F m m m) (identityMat m) m m)
    (fg : Γ ⊢[PRAAx] matEq (matMul F G m m m) (identityMat m) m m)
    (comm : let M := fractionalMove p a B U z m b r
      let S := clearPower p a (matMul (complement M m) G m m m) m
      Γ ⊢[PRAAx] modAt p (e+(e+k)) (matMul A S m m m) (matMul S A' m m m) m m) :
    Γ ⊢[PRAAx] respects p (a+k) m r c U X G ⋏ respects p (a+k) m t b V B F := by
  have f := x
  unfold plane at f
  ipra_obtain ⟨ib,_,_,iu,_,_,_,ub,_⟩ := f
  ipra_obtain ⟨iS,it⟩ := cleared_shear_integral a hp ib iu iz ig iF
  ipra_obtain ⟨st,ts⟩ := cleared_shear_inverse p a z ub gf fg
  have depth := transition_depth hp he x y iS it st ts comm
  exact transition_respects (a := a) (z := z) hp ig iF ub (matEq_refl _ _ _) (matEq_refl _ _ _) depth

#print axioms clearPower_product
#print axioms cleared_shear_integral
#print axioms cleared_shear_inverse
#print axioms cleared_shear_respects

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
