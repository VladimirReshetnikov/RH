import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicAction

/-! # Commutation of cyclic operators

Any operator commuting with the generator commutes with all its
powers, with the orbit sum and with its successive prefix sums. -/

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

def commutes (A B m : PTm n) :=
  matEq (matMul A B m m m) (matMul B A m m m) m m

ipra_subst commutes

theorem flip {A B m : PTm n} (e : Γ ⊢[PRAAx] commutes A B m) :
    Γ ⊢[PRAAx] commutes B A m := matEq_symm e

theorem commute_id (A m : PTm n) : Γ ⊢[PRAAx] commutes A (identityMat m) m :=
  matEq_trans (matMul_id_right _ _ _) (matEq_symm (matMul_id_left _ _ _))

theorem commute_zero (A m : PTm n) : Γ ⊢[PRAAx] commutes A (zeroMat m m) m :=
  matEq_trans (matMul_zero_right _ _ _ _) (matEq_symm (matMul_zero_left _ _ _ _))

theorem commute_add {A B C m : PTm n}
    (b : Γ ⊢[PRAAx] commutes A B m) (c : Γ ⊢[PRAAx] commutes A C m) :
    Γ ⊢[PRAAx] commutes A (matAdd B C m m) m :=
  matEq_trans (matMul_add_right A B C m m m)
    (matEq_trans (matAdd_congr_matEq b c) (matEq_symm (matMul_add_left B C A m m m)))

theorem commute_mul {A B C m : PTm n}
    (b : Γ ⊢[PRAAx] commutes A B m) (c : Γ ⊢[PRAAx] commutes A C m) :
    Γ ⊢[PRAAx] commutes A (matMul B C m m m) m :=
  matEq_trans (matEq_symm (matMul_assoc A B C m m m m))
    (matEq_trans (matMul_congr_left C m m m b)
    (matEq_trans (matMul_assoc B A C m m m m)
    (matEq_trans (matMul_congr_right B m m m c) (matEq_symm (matMul_assoc B C A m m m m)))))

theorem commute_difference {A T m : PTm n} (e : Γ ⊢[PRAAx] commutes A T m) :
    Γ ⊢[PRAAx] commutes A (difference T m) m :=
  matEq_trans (matMul_sub_right A _ T m m m)
    (matEq_trans (matSub_congr_matEq (commute_id A m) e) (matEq_symm (matMul_sub_left _ T A m m m)))

theorem commute_power {A T m : PTm n} (i : PTm n) (e : Γ ⊢[PRAAx] commutes A T m) :
    Γ ⊢[PRAAx] commutes A (power T m i) m := by
  ipra_binduct i using [subst_commutes,subst_power]
  · ipra_rw [power_zero] using [subst_commutes]
    exact commute_id _ _
  · ipra_step [ih] with [e] using [subst_commutes,subst_power]
    ipra_rw [power_succ] using [subst_commutes]
    exact commute_mul e ih

theorem commute_sum {A T m : PTm n} (i : PTm n) (e : Γ ⊢[PRAAx] commutes A T m) :
    Γ ⊢[PRAAx] commutes A (orbitSum T m i) m := by
  ipra_binduct i using [subst_commutes,subst_orbitSum]
  · ipra_rw [orbit_zero] using [subst_commutes]
    exact commute_zero _ _
  · ipra_step [ih] with [e] using [subst_commutes,subst_orbitSum]
    ipra_rw [orbit_succ] using [subst_commutes]
    exact commute_add ih (commute_power _ e)

theorem commute_primitive {A T m : PTm n} (i : PTm n) (e : Γ ⊢[PRAAx] commutes A T m) :
    Γ ⊢[PRAAx] commutes A (primitive T m i) m := by
  ipra_binduct i using [subst_commutes,subst_primitive]
  · ipra_rw [primitive_zero] using [subst_commutes]
    exact commute_zero _ _
  · ipra_step [ih] with [e] using [subst_commutes,subst_primitive]
    ipra_rw [primitive_succ] using [subst_commutes]
    exact commute_add ih (commute_sum _ e)

#print axioms commute_primitive

end LeanProofs.IPRA.Analysis.RationalCyclicAction
