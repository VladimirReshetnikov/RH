import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionLoss
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSylvesterCompression

/-! # Diagonal blocks under a fractional shear

For a lower left block F, conjugation by I + p⁻ᵃ B Z U adds
p⁻ᵃ Z F to the top action and subtracts p⁻ᵃ F Z from the bottom
action. The block F itself is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 23500

namespace LeanProofs.IPRA.Analysis

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat)
open RationalDivision (rationalEq_of_eq)
open RationalIndependentColumns (complement subst_complement)
open RationalLocalModuleLength (pInvPow subst_pInvPow scaleMat_pPow_pInvPow)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_congr_matEq)
open RationalRadicalConjugacy (embed subst_embed compress shear subst_shear)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k m b r B C D U K X Z : PTm n}

namespace RationalMatrixValuation

theorem clear_power_inverse (a X m r : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode (pw p a)) (scaleMat (pInvPow p a) X m r) m r) X m r :=
  matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq (pPow_code p a).eqSymm) (matEq_refl _ _ _))
    (scaleMat_pPow_pInvPow p a X m r hp)

theorem divide_power_bound (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] bound p X m r (ZT.ofNat (a+k))) :
    Γ ⊢[PRAAx] bound p (scaleMat (pInvPow p a) X m r) m r (ZT.ofNat k) :=
  cancel_power_bound (e := a) hp (of_equal hp (clear_power_inverse a X m r hp) h)

#print axioms clear_power_inverse
#print axioms divide_power_bound

end RationalMatrixValuation

namespace RationalSlicedFrame

open RationalMatrixValuation

def fractionalMove (p a B U Z m b r : PTm n) :=
  scaleMat (pInvPow p a) (embed B U Z m b r) m m

def movedAction (K M m : PTm n) :=
  matMul (matMul (shear M m) K m m m) (complement M m) m m m

ipra_subst fractionalMove [subst_scaleMat,subst_pInvPow,subst_embed]
ipra_subst movedAction [subst_matMul,subst_shear,subst_complement]

theorem clear_fractionalMove (a B U Z m b r : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let M := fractionalMove p a B U Z m b r
    Γ ⊢[PRAAx] matEq (scaleMat (natCode (pw p a)) M m m) (embed B U Z m b r) m m :=
  clear_power_inverse a (embed B U Z m b r) m m hp

theorem moved_blocks (hp : Γ ⊢[PRAAx] prime p)
    (iz : Γ ⊢[PRAAx] integralRect p Z b r)
    (ub : Γ ⊢[PRAAx] matEq (matMul U B r m b) (zeroMat r b) r b)
    (cb : Γ ⊢[PRAAx] matEq (matMul C B b m b) (identityMat b) b b)
    (ud : Γ ⊢[PRAAx] matEq (matMul U D r m r) (identityMat r) r r)
    (corner : Γ ⊢[PRAAx] bound p (compress U B K m r b) r b (ZT.ofNat (a+k))) :
    let M := fractionalMove p a B U Z m b r
    let K' := movedAction K M m
    Γ ⊢[PRAAx] modAt p k (compress C B K' m b b) (compress C B K m b b) b b ⋏
      modAt p k (compress U D K' m r r) (compress U D K m r r) r r ⋏
      matEq (compress U B K' m r b) (compress U B K m r b) r b := by
  intro M K'
  refine .andI ?_ (.andI ?_ ?_)
  · refine of_equal hp ?_ (divide_power_bound hp (integral_left hp iz corner))
    unfold K' M movedAction fractionalMove shear complement compress embed
    ipra_mat_expr [ub,cb]
  · refine symmAt hp (of_equal hp ?_ (divide_power_bound hp (integral_right hp corner iz)))
    unfold K' M movedAction fractionalMove shear complement compress embed
    ipra_mat_expr [ub,ud]
  · unfold K' M movedAction fractionalMove shear complement compress embed
    ipra_mat_expr [ub]

#print axioms clear_fractionalMove
#print axioms moved_blocks

end RationalSlicedFrame

end LeanProofs.IPRA.Analysis
