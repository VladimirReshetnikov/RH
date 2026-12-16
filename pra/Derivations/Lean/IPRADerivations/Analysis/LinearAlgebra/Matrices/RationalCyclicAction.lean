import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Powers, orbit sums and sums of orbit sums

All operators act on rational matrices by left multiplication.
The recursions use the same ambient dimension, including for zero
and one terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra
open RationalBlockTriangular
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matSub_self
  matAdd_sub_cancel matMul_sub_left matMul_sub_right)
open RationalLocalExceptional (matMul_add_left matMul_add_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def initPower : PTm 1 := identityMat (sndT (var 0))
private def nextPower : PTm 3 :=
  let m := sndT (var 2)
  matMul (fstT (var 2)) (var 1) m m m

def power (T m i : PTm n) := ap2 (rec2 initPower nextPower) i (pairT T m)

private def initSum : PTm 1 := zeroMat (sndT (var 0)) (sndT (var 0))
private def nextSum : PTm 3 :=
  let m := sndT (var 2)
  matAdd (var 1) (power (fstT (var 2)) m (var 0)) m m

def orbitSum (T m i : PTm n) := ap2 (rec2 initSum nextSum) i (pairT T m)

private def nextPrimitive : PTm 3 :=
  let m := sndT (var 2)
  matAdd (var 1) (orbitSum (fstT (var 2)) m (var 0)) m m

def primitive (T m i : PTm n) := ap2 (rec2 initSum nextPrimitive) i (pairT T m)
def difference (T m : PTm n) := matSub (identityMat m) T m m

ipra_subst power
ipra_subst orbitSum
ipra_subst primitive
ipra_subst difference

theorem power_zero (T m : PTm n) : Γ ⊢[PRAAx] power T m zero ≐ identityMat m := by
  ipra_eval [power,initPower,subst_identityMat]

theorem power_succ (T m i : PTm n) :
    Γ ⊢[PRAAx] power T m (succ i) ≐ matMul T (power T m i) m m m := by
  ipra_eval [power,nextPower,subst_matMul]

theorem orbit_zero (T m : PTm n) : Γ ⊢[PRAAx] orbitSum T m zero ≐ zeroMat m m := by
  ipra_eval [orbitSum,initSum,subst_zeroMat]

theorem orbit_succ (T m i : PTm n) :
    Γ ⊢[PRAAx] orbitSum T m (succ i) ≐ matAdd (orbitSum T m i) (power T m i) m m := by
  ipra_eval [orbitSum,nextSum,subst_matAdd,subst_power]

theorem primitive_zero (T m : PTm n) : Γ ⊢[PRAAx] primitive T m zero ≐ zeroMat m m := by
  ipra_eval [primitive,initSum,subst_zeroMat]

theorem primitive_succ (T m i : PTm n) :
    Γ ⊢[PRAAx] primitive T m (succ i) ≐ matAdd (primitive T m i) (orbitSum T m i) m m := by
  ipra_eval [primitive,nextPrimitive,subst_matAdd,subst_orbitSum]

theorem diff_apply (T X m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (difference T m) X m m k)
      (matSub X (matMul T X m m k) m k) m k :=
  matEq_trans (matMul_sub_left _ T X m m k)
    (matSub_congr_matEq (matMul_id_left _ _ _) (matEq_refl _ _ _))

#print axioms primitive_succ
#print axioms diff_apply

end LeanProofs.IPRA.Analysis.RationalCyclicAction
