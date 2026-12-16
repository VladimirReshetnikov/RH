import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSelector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockUpdate

/-! # Preserving a prefix of fixed column blocks

At stage i the map A C fixes the first i block columns of A.
An update preserves this property on the old prefix. Once all blocks
are fixed the selector criterion gives A C A = A. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A C u v h i j : PTm n}

def fixed (A C u v h i : PTm n) :=
  let m := u*h
  let k := v*h
  let X := matMul A (selector v h i) m k h
  matEq (matMul (matMul A C m k m) X m m h) X m h

def fixes (A C u v h i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift i) ⟶ fixed (Syn.shift A) (Syn.shift C)
    (Syn.shift u) (Syn.shift v) (Syn.shift h) (var 0))

ipra_subst fixed [subst_matEq,subst_matMul,subst_selector]
ipra_subst fixes [Syn.shift_subst,Syn.subst_shift,subst_fixed]

theorem fixes_at (old : Γ ⊢[PRAAx] fixes A C u v h i) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] fixed A C u v h j := by
  ipra_elim old at j with [hj] using [fixes,subst_fixed]

theorem fixes_zero (A C u v h : PTm n) : Γ ⊢[PRAAx] fixes A C u v h zero := by
  ipra_enter [hj] using [fixes,subst_fixed]
  exact lt_irrefl _ _ (lt_of_lt_of_le hj (zero_le _))

theorem fixes_succ (old : Γ ⊢[PRAAx] fixes A C u v h i)
    (next : Γ ⊢[PRAAx] fixed A C u v h i) :
    Γ ⊢[PRAAx] fixes A C u v h (succ i) := by
  unfold fixes
  ipra_enter [hj] with [old,next] using [subst_fixed,subst_fixes]
  ipra_rcases lt_or_eq_of_le (Order.le_of_lt_succ hj) as prior | last with [old,next]
  · exact fixes_at old prior
  ipra_rw [last] using [subst_fixed]
  exact next

theorem fixes_extend (W : PTm n) (old : Γ ⊢[PRAAx] fixes A C u v h i)
    (next : Γ ⊢[PRAAx] fixed A (extend A C (selector v h i) W (u*h) (v*h) h) u v h i) :
    Γ ⊢[PRAAx] fixes A (extend A C (selector v h i) W (u*h) (v*h) h) u v h (succ i) := by
  refine fixes_succ ?_ next
  unfold fixes
  ipra_enter [hj] with [old] using [subst_fixed,subst_fixes,subst_extend,subst_selector]
  exact extend_fixed _ _ _ (fixes_at old hj)

theorem fixes_all (all : Γ ⊢[PRAAx] fixes A C u v h v) :
    Γ ⊢[PRAAx] matEq (matMul (matMul A C (u*h) (v*h) (u*h)) A (u*h) (u*h) (v*h))
      A (u*h) (v*h) := by
  apply matEq_of_selectors
  ipra_enter [hi] with [all] using [onSelectors,subst_matEq,subst_matMul,subst_selector,subst_fixes]
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _) (fixes_at all hi)

#print axioms fixes_zero
#print axioms fixes_succ
#print axioms fixes_extend
#print axioms fixes_all

end LeanProofs.IPRA.Analysis.RationalBlockRank
