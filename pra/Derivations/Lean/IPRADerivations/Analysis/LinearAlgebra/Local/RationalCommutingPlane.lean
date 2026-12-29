import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlanePairing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSmithFrame
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSylvesterCompression

/-! # The lower left block of a commuting action

An integral intertwiner still works after replacing both cleared
actions by local representatives and cancelling their common factor.
For a stable plane, the lower left block of the action loses only
the exponent used to clear the projector. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalMatrixValuation
open RationalRadicalConjugacy (compress)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k l e m d X W W' V V' A b r B C D U : PTm n}

theorem cancel_intertwining (hp : Γ ⊢[PRAAx] prime p) (ix : Γ ⊢[PRAAx] integralRect p X m d)
    (src : Γ ⊢[PRAAx] modAt p (l+k) W (scaleMat (natCode (pw p l)) V d d) d d)
    (tgt : Γ ⊢[PRAAx] modAt p (l+k) W' (scaleMat (natCode (pw p l)) V' m m) m m)
    (eq : Γ ⊢[PRAAx] modAt p (l+k) (matMul X W m d d) (matMul W' X m m d) m d) :
    Γ ⊢[PRAAx] modAt p k (matMul X V m d d) (matMul V' X m m d) m d := by
  let c := natCode (pw p l)
  have a := congrAt hp (leftAt hp ix src) (matEq_refl _ _ _) (scaleMat_mul_left c X V m d d)
  have b := congrAt hp (rightAt hp tgt ix) (matEq_refl _ _ _) (scaleMat_mul_right c V' X m m d)
  exact cancelPowerAt hp (transAt hp (symmAt hp a) (transAt hp eq b))

theorem commuting_corner (hp : Γ ⊢[PRAAx] prime p) (iv : Γ ⊢[PRAAx] integralRect p V m m)
    (f : Γ ⊢[PRAAx] plane p e k A m b r B C D U)
    (comm : Γ ⊢[PRAAx] modAt p (e+(e+k)) (matMul A V m m m) (matMul V A m m m) m m) :
    Γ ⊢[PRAAx] bound p (compress U B V m r b) r b (ZT.ofNat (e+k)) := by
  unfold plane at f
  ipra_obtain ⟨ib,_,_,iu,_,_,_,_,_,ab,ua⟩ := f
  exact of_equal hp (matMul_assoc U V B r m m b) (invariant_plane hp iv iu ib comm ua ab)

#print axioms cancel_intertwining
#print axioms commuting_corner

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
