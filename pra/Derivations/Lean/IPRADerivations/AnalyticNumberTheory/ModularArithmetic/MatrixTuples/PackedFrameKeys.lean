import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIntertwiningKeys
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameRecovery
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameIntertwining

/-! # Comparing two lattices through the same index

Every exact change of coordinates gives matching indices. Conversely,
a match gives two conclusions at different precisions. All power trace
digits agree, while pulling back the matrix itself costs a digits. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 21400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra
open RationalMatrixValuation (eqAt traceSignature)
open RationalSlicedFrame
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k t e i A m b r B C D U X Y : PTm n}

def sourceKey (p a k B C D U m b r X : PTm n) :=
  forwardKey p k m (RationalSlicedFrame.frameScale (natCode (pw p a)) B C D U m b r)
    (returnScale p a B C D U m b r) X

def targetKey (p a k B C D U m b r Y : PTm n) :=
  reverseKey p k m (RationalSlicedFrame.frameScale (natCode (pw p a)) B C D U m b r)
    (returnScale p a B C D U m b r) Y

ipra_subst sourceKey [subst_forwardKey,RationalSlicedFrame.subst_frameScale,subst_returnScale,subst_natCode,subst_ap2]
ipra_subst targetKey [subst_reverseKey,RationalSlicedFrame.subst_frameScale,subst_returnScale,subst_natCode,subst_ap2]

theorem frameKeys_eq (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (eq : Γ ⊢[PRAAx] matEq X (inScaledFrame p a B C D U m b r Y) m m) :
    Γ ⊢[PRAAx] sourceKey p a k B C D U m b r X ≐ targetKey p a k B C D U m b r Y := by
  ipra_obtain ⟨f,g,_⟩ := frameScale_links hp x eq
  exact keys_eq hp (frameScale_integral a hp x) (frameScale_clear_integral a hp x)
    ix iy (eqAt hp f) (eqAt hp g)

theorem frameKeys_recover (N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (depth : Γ ⊢[PRAAx] le (a+t) k)
    (eq : Γ ⊢[PRAAx] sourceKey p a k B C D U m b r X ≐ targetKey p a k B C D U m b r Y) :
    let Z := inScaledFrame p a B C D U m b r Y
    Γ ⊢[PRAAx] integralRect p Z m m ⋏ localPack p t m m X ≐ localPack p t m m Z ⋏
      traceSignature p k m N X ≐ traceSignature p k m N Y := by
  have h := keys_match hp (frameScale_integral a hp x) (frameScale_clear_integral a hp x) ix iy eq
  have q := frameScale_recover_at hp x depth h.andE₁
  have iz := inScaledFrame_integral_of_at hp ix q
  exact ipra_and [iz,localPack_eq_of_modAt hp ix iz q,frameScale_signature N hp x ix iy h.andE₁ h.andE₂]

#print axioms frameKeys_eq
#print axioms frameKeys_recover

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
