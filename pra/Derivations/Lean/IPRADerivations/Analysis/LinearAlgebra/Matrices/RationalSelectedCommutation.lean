import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActionAverage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGroupedCancellation

/-! # Commutation survives selection of a fibre

A multiplier commuting with all entries of a matrix family also
commutes with the sum over any class of a finite label map. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 16800

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra


open RationalProjectedEnergy (preserves preserves_at subst_preserves commute_matSum)
open RationalCyclicAction (commutes commute_zero)
open RationalMatrixAlgebra
open RationalGreedySubspaceSelection (matSum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2} {N d F y : PTm n}

theorem preserves_kept (t : PTm 2) (j z : PTm n) (h : Γ ⊢[PRAAx] preserves A F N d y) :
    Γ ⊢[PRAAx] preserves (kept t A) F N d (arguments j d z y) := by
  unfold preserves
  ipra_enter [hi] with [h] using [subst_preserves,subst_matEq,subst_matMul,subst_inst2,subst_arguments]
  ipra_scope i _ _ shifting [j,z,d,F,y]
  have e := preserves_at h hi
  ipra_cases (eq_or_ne (inst2 t i z') j') as [hit,miss] with [e]
  · ipra_rw [kept_hit A d' y' hit] using [subst_matEq,subst_matMul]
    exact e
  ipra_rw [kept_miss A d' y' miss] using [subst_matEq,subst_matMul]
  exact commute_zero F' d'

theorem commutes_sum_kept (t : PTm 2) (j z : PTm n) (h : Γ ⊢[PRAAx] preserves A F N d y) :
    Γ ⊢[PRAAx] commutes F (matSum (kept t A) N (arguments j d z y) d) d :=
  commute_matSum (preserves_kept t j z h)

#print axioms preserves_kept
#print axioms commutes_sum_kept

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
