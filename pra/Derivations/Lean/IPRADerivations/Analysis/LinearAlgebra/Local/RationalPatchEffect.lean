import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedMarking
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralPatch
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearChange

/-! # Realizing a prescribed local change of an integral action

The local model may be fractional. An integral comparison for its
conjugated action suffices to realize the same residue by a global
integer matrix. In particular the local shear equation prescribes
a right factor I + Y, which need not be the identity modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd zeroMat integralRect_matAdd)
open RationalIntegralBlocks (integerRect integral_of_integer)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation
open RationalRadicalConjugacy (shear)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k D X Y K T m : PTm n}

theorem patchMove_action_model (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] neg (dvd p D))
    (ix : Γ ⊢[PRAAx] integralRect p X m m)
    (sq : Γ ⊢[PRAAx] matEq (matMul X X m m m) (zeroMat m m) m m)
    (ik : Γ ⊢[PRAAx] integerRect K m m) (it : Γ ⊢[PRAAx] integralRect p T m m)
    (target : Γ ⊢[PRAAx] modAt p k (movedAction K (undoPower p a X m) m) T m m) :
    let U := movedAction K (patchMove p a k D X m) m
    Γ ⊢[PRAAx] integerRect U m m ⋏ modAt p k U T m m := by
  have i := (integral_product_pair hp it target).andE₁
  have u := patchMove_action_at hp hk hd ix sq i
  exact .andI (patchMove_action_integer hp ik u.andE₁) (transAt hp u.andE₂ target)

theorem patchMove_action_effect (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] neg (dvd p D))
    (ix : Γ ⊢[PRAAx] integralRect p X m m) (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (sq : Γ ⊢[PRAAx] matEq (matMul X X m m m) (zeroMat m m) m m)
    (ik : Γ ⊢[PRAAx] integerRect K m m)
    (eq : Γ ⊢[PRAAx] modAt p (a+k) (matAdd (matMul K X m m m)
      (scaleMat (natCode (pw p a)) (matMul K Y m m m) m m) m m) (matMul X K m m m) m m)
    (small : Γ ⊢[PRAAx] bound p (matMul (matMul X K m m m) X m m m) m m (ZT.ofNat (a+(a+k)))) :
    let U := movedAction K (patchMove p a k D X m) m
    Γ ⊢[PRAAx] integerRect U m m ⋏ modAt p k U (matMul K (shear Y m) m m m) m m := by
  have i := integralRect_matAdd _ _ _ _ _ hp (integralRect_identityMat _ _ hp) iy
  exact patchMove_action_model hp hk hd ix sq ik
    (integralRect_matMul _ _ _ _ _ _ hp (integral_of_integer hp ik) i)
    (shear_change hp (clear_power_inverse a X m m hp) eq small)

#print axioms patchMove_action_model
#print axioms patchMove_action_effect

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
