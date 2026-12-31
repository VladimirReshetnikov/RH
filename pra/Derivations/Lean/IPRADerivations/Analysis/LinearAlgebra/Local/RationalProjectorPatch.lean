import IPRADerivations.Core.Conjunction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalChartCorrection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKroneckerCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixIntegralityTactic

/-! # Patching a local automorphism along an approximate projector

If AP = I, the error in the product of the two patches is
((A − I)(P − I)) ⊗ (S² − S). A projector modulo a positive power
of p therefore supplies an integral inverse at p after correction. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.RationalProjectorPatch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd subst_matAdd matNeg matNeg_congr_matEq integralRect_matAdd)
open RationalKroneckerProduct (matKron subst_matKron integralRect_matKron matKron_congr_matEq
  matKron_add_left matKron_neg_left matMul_matKron)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub integralRect_matSub)
open RationalMatrixValuation (modAt of_equal congrAt kronLeftAt correctedInverse
  subst_correctedInverse corrected_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k A P S m h : PTm n}

def patch (A S m h : PTm n) :=
  matAdd (identityMat (m*h)) (matKron (matSub A (identityMat m) m m) S m m h h) (m*h) (m*h)

ipra_subst patch [subst_matAdd,subst_identityMat,subst_matKron,subst_matSub]

def patchInverse (p A P S m h : PTm n) :=
  correctedInverse p (patch A S m h) (patch P S m h) (m*h) (m*h)

ipra_subst patchInverse [subst_correctedInverse,subst_patch]

theorem patch_integral (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (is : Γ ⊢[PRAAx] integralRect p S h h) :
    Γ ⊢[PRAAx] integralRect p (patch A S m h) (m*h) (m*h) :=
  integralRect_matAdd _ _ _ _ _ hp (integralRect_identityMat p (m*h) hp)
    (integralRect_matKron _ _ _ _ _ _ _ hp
      (integralRect_matSub hp ia (integralRect_identityMat p m hp)) is)

theorem patch_modAt (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ip : Γ ⊢[PRAAx] integralRect p P m m)
    (ap : Γ ⊢[PRAAx] matEq (matMul A P m m m) (identityMat m) m m)
    (sq : Γ ⊢[PRAAx] modAt p k (matMul S S h h h) S h h) :
    let d := m*h
    Γ ⊢[PRAAx] modAt p k (matMul (patch A S m h) (patch P S m h) d d d) (identityMat d) d d := by
  intro d
  let X := matSub A (identityMat m) m m
  let Y := matSub P (identityMat m) m m
  have prod : Γ ⊢[PRAAx] integralRect p (matMul X Y m m m) m m := by
    dsimp only [X,Y]
    ipra_mat_integral
  have cancel : Γ ⊢[PRAAx] matEq (matMul X Y m m m) (matNeg (matAdd X Y m m) m m) m m := by
    dsimp only [X,Y]
    ipra_mat_expr [ap]
  have lift := matEq_trans (matKron_congr_matEq cancel (matEq_refl S h h))
    (matEq_trans (matKron_neg_left _ _ _ _ _ _) (matNeg_congr_matEq (matKron_add_left X Y S m m h h)))
  have near := congrAt hp (kronLeftAt hp prod sq) (matMul_matKron X S Y S m m m h h h) lift
  refine of_equal hp ?_ near
  dsimp only [patch,d,X,Y]
  ipra_mat_expr

theorem patch_corrected (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (inv : Γ ⊢[PRAAx] unimodular p A P m) (is : Γ ⊢[PRAAx] integralRect p S h h)
    (sq : Γ ⊢[PRAAx] modAt p k (matMul S S h h h) S h h) :
    let Z := patchInverse p A P S m h
    Γ ⊢[PRAAx] unimodular p (patch A S m h) Z (m*h) ⋏
      modAt p k Z (patch P S m h) (m*h) (m*h) := by
  ipra_obtain ⟨ia,ip,ap,_⟩ := inv
  ipra_obtain ⟨iz,az,za,near⟩ := corrected_inverse hp hk (patch_integral hp ip is)
    (patch_modAt hp ia ip ap sq)
  exact .andI (ipra_and [patch_integral hp ia is,iz,az,za]) near

theorem patch_unimodular (hp : Γ ⊢[PRAAx] prime p)
    (inv : Γ ⊢[PRAAx] unimodular p A P m) (is : Γ ⊢[PRAAx] integralRect p S h h)
    (sq : Γ ⊢[PRAAx] modAt p one (matMul S S h h h) S h h) :
    Γ ⊢[PRAAx] unimodular p (patch A S m h) (patchInverse p A P S m h) (m*h) :=
  (patch_corrected hp (le_refl one) inv is sq).andE₁

#print axioms subst_patch
#print axioms subst_patchInverse
#print axioms patch_integral
#print axioms patch_modAt
#print axioms patch_corrected
#print axioms patch_unimodular

end LeanProofs.IPRA.Analysis.RationalProjectorPatch
