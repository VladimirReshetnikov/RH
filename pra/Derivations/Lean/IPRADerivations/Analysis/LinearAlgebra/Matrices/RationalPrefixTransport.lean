import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagBlocks

/-! # Transport a prefix relation and solve for the complete tail

A relation involving only the first columns of a matrix still
transports through the full matrix equation. In the other direction,
a sequence of local span tests gives one correction for the entire
remaining block, including the final columns. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalLocalDefect (matMul_subMat_cols)
open RationalLocalLattice (matEq_subMat_zero)
open RationalMatrixAlgebra
open private matEq_subMat_zero_id from IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

variable {n : ℕ} {Γ : List (Fm PTm n)} {X B F A U V b d w j m h k t : PTm n}

namespace RationalMatrixAlgebra

theorem product_prefix (small : Γ ⊢[PRAAx] le j w)
    (eq : Γ ⊢[PRAAx] matEq (matMul X B b d w) F b w) :
    Γ ⊢[PRAAx] matEq (matMul X B b d j) F b j := by
  have fit := le_congr (zero_add j).eqSymm (.eqRefl w) small
  exact matEq_trans (matMul_congr_right X b d j (matEq_symm (matEq_subMat_zero_id B d j)))
    (matEq_trans (matMul_subMat_cols X B b d zero j w fit)
      (matEq_trans (matEq_subMat_zero (le_refl b) small eq) (matEq_subMat_zero_id F b j)))

theorem transport_prefix (small : Γ ⊢[PRAAx] le j w)
    (map : Γ ⊢[PRAAx] matEq (matMul X B b d w) F b w)
    (eq : Γ ⊢[PRAAx] matEq (matMul A U d w m) (matMul B V d j m) d m) :
    Γ ⊢[PRAAx] matEq (matMul (matMul X A b d w) U b w m) (matMul F V b j m) b m :=
  matEq_trans (matMul_assoc X A U b d w m)
    (matEq_trans (matMul_congr_right X b d m eq)
      (matEq_trans (matEq_symm (matMul_assoc X B V b d j m))
        (matMul_congr_left V b j m (product_prefix small map))))

#print axioms product_prefix
#print axioms transport_prefix

end RationalMatrixAlgebra

namespace RationalTailSystem

theorem solve_interval (rows : Γ ⊢[PRAAx] steps A B d j h t)
    (width : Γ ⊢[PRAAx] k ≐ t*h) (size : Γ ⊢[PRAAx] j+k ≐ w) :
    Γ ⊢[PRAAx] solvable A B d j k w := by
  have base := test_zero (Γ := Γ) A B d j w
  have room := le_congr (congrAdd (.eqRefl j) width) size (le_refl (j+k))
  have all := follow base.andE₁ base.andE₂ rows (le_refl t) room
  ipra_rw [← width] at all using [subst_kills]
  exact of_test all

#print axioms solve_interval

end RationalTailSystem
end LeanProofs.IPRA.Analysis
