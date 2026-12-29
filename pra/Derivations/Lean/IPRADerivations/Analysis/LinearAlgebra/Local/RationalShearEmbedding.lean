import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaneActions
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaneLabel

/-! # Lifting a rectangular shear equation to the whole action

Under KB ≡ BW and UK ≡ TU, the embedding X ↦ BXU takes
WZ + H WR ≡ ZT to a commutator equation for K. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation
open RationalRadicalConjugacy (embed)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m b r B U K W T H Z R : PTm n}

theorem embed_action_left (hp : Γ ⊢[PRAAx] prime p)
    (iu : Γ ⊢[PRAAx] integralRect p U r m) (iz : Γ ⊢[PRAAx] integralRect p Z b r)
    (kb : Γ ⊢[PRAAx] modAt p k (matMul K B m m b) (matMul B W m b b) m b) :
    Γ ⊢[PRAAx] modAt p k (matMul K (embed B U Z m b r) m m m)
      (embed B U (matMul W Z b b r) m b r) m m := by
  refine congrAt hp (rightAt hp (rightAt hp kb iz) iu) ?_ ?_ <;> unfold embed <;> ipra_mat_mul

theorem embed_action_right (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (iz : Γ ⊢[PRAAx] integralRect p Z b r)
    (uk : Γ ⊢[PRAAx] modAt p k (matMul U K r m m) (matMul T U r r m) r m) :
    Γ ⊢[PRAAx] modAt p k (matMul (embed B U Z m b r) K m m m)
      (embed B U (matMul Z T b r r) m b r) m m := by
  refine congrAt hp (leftAt hp (integralRect_matMul _ _ _ _ _ _ hp ib iz) uk) ?_ ?_ <;>
    unfold embed <;> ipra_mat_mul

theorem embed_shear_equation (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (iu : Γ ⊢[PRAAx] integralRect p U r m)
    (iz : Γ ⊢[PRAAx] integralRect p Z b r) (ir : Γ ⊢[PRAAx] integralRect p R b r)
    (kb : Γ ⊢[PRAAx] modAt p k (matMul K B m m b) (matMul B W m b b) m b)
    (uk : Γ ⊢[PRAAx] modAt p k (matMul U K r m m) (matMul T U r r m) r m)
    (eq : Γ ⊢[PRAAx] modAt p k (matAdd (matMul W Z b b r)
      (scaleMat (natCode H) (matMul W R b b r) b r) b r) (matMul Z T b r r) b r) :
    let X := embed B U Z m b r
    let Y := embed B U R m b r
    Γ ⊢[PRAAx] modAt p k (matAdd (matMul K X m m m)
      (scaleMat (natCode H) (matMul K Y m m m) m m) m m) (matMul X K m m m) m m := by
  have a := addAt hp (embed_action_left hp iu iz kb) (scaleAt H hp (embed_action_left hp iu ir kb))
  have b := embed_action_right hp ib iz uk
  refine transAt hp a (transAt hp ?_ (symmAt hp b))
  refine congrAt hp (rightAt hp (leftAt hp ib eq) iu) ?_ (matEq_refl _ _ _)
  unfold embed
  ipra_mat_expr

#print axioms embed_action_left
#print axioms embed_action_right
#print axioms embed_shear_equation

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
