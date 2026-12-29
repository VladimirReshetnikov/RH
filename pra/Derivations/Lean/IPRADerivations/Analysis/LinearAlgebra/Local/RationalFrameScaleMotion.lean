import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaneLabel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameScaleTransition

/-! # Fractional shear conjugation in a scaled frame

Scaling the complementary summand by p^a absorbs the denominator
of the shear. A lower left corner divisible by p^a keeps the action
integral in the new coordinates. Both directions of conjugation are
exact and require no bound on the entries of the shear parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIndependentColumns (complement)
open RationalLocalModuleLength (pInvPow subst_pInvPow)
open RationalMatrixAlgebra
open RationalMatrixValuation (bound)
open RationalRadicalConjugacy (compress embed shear)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k e i A m b r B C D U K : PTm n}

def inScaledFrame (p a B C D U m b r K : PTm n) :=
  let P := frameScale (natCode (pw p a)) B C D U m b r
  let R := frameScale (pInvPow p a) B C D U m b r
  matMul R (matMul K P m m m) m m m

ipra_subst inScaledFrame [subst_matMul,subst_frameScale,subst_natCode,subst_pInvPow,subst_ap2]

theorem inScaledFrame_integral (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (corner : Γ ⊢[PRAAx] bound p (compress U B K m r b) r b (ZT.ofNat (a+k))) :
    Γ ⊢[PRAAx] integralRect p (inScaledFrame p a B C D U m b r K) m m :=
  (frameScale_transition (a := a) (k := k) (G := K) hp x x (.andI ik corner)).andE₁

theorem frameShear_unimodular {Z : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (iz : Γ ⊢[PRAAx] integralRect p Z b r) :
    let E := embed B U Z m b r
    Γ ⊢[PRAAx] unimodular p (shear E m) (complement E m) m := by
  dsimp only [plane] at x
  ipra_obtain ⟨ib,_,_,iu,_,_,_,ub,_⟩ := x
  have ii := integralRect_identityMat p m hp
  have ie := embed_integral hp ib iu iz
  refine .andI (RationalBlockTriangular.integralRect_matAdd _ _ _ _ _ hp ii ie)
    (.andI (RationalMatrixTraceAndProjectors.integralRect_matSub hp ii ie) (.andI ?_ ?_))
  all_goals dsimp only [shear,complement,embed]
  all_goals ipra_mat_expr [ub]

theorem inScaledFrame_motion (a Z K : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U) :
    let M := fractionalMove p a B U Z m b r
    let E := embed B U Z m b r
    let J := inScaledFrame p a B C D U m b r K
    Γ ⊢[PRAAx] matEq (inScaledFrame p a B C D U m b r (movedAction K M m))
      (movedAction J E m) m m ⋏
      matEq (inScaledFrame p a B C D U m b r
        (matMul (matMul (complement M m) K m m m) (shear M m) m m m))
        (matMul (matMul (complement E m) J m m m) (shear E m) m m m) m m := by
  have pr := (frameScale_inverse a hp x).andE₁
  have h := frameScale_shear a Z hp x
  dsimp only [movedAction,inScaledFrame]
  refine .andI ?_ ?_ <;> ipra_mat_mul [matEq_symm h.andE₁,matEq_symm h.andE₂,pr]

#print axioms inScaledFrame_integral
#print axioms frameShear_unimodular
#print axioms inScaledFrame_motion

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
