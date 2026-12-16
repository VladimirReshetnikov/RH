import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection

/-! # Fixed left and right factors commute with finite averaging -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra

open RationalMatrixAlgebra
open RationalBlockTriangular (matAdd_congr_matEq matMul_zero_left matMul_zero_right)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalLocalInversion (scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right)
open RationalDivision (reciprocal rationalEq_refl)
open GaussianRationalSyntheticBounds (natCode)
open RationalGreedySubspaceSelection (matAvg matSum matSum_zero matSum_succ subst_matSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factors (F B : PTm 2) (L R m t N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (matMul (matMul (Syn.shift L) (inst2 F (var 0) (Syn.shift x))
      (Syn.shift m) (Syn.shift t) (Syn.shift t)) (Syn.shift R) (Syn.shift m) (Syn.shift t) (Syn.shift m))
      (inst2 B (var 0) (Syn.shift y)) (Syn.shift m) (Syn.shift m))

ipra_subst factors [Syn.shift_subst,Syn.subst_shift]

theorem factors_at {F B : PTm 2} {L R m t N x y j : PTm n}
    (h : Γ ⊢[PRAAx] factors F B L R m t N x y) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (matMul (matMul L (inst2 F j x) m t t) R m t m) (inst2 B j y) m m := by
  ipra_elim h at j with [hj] using [factors,subst_matEq,subst_matMul,subst_inst2]

theorem factors_step {F B : PTm 2} {L R m t N x y j : PTm n}
    (h : Γ ⊢[PRAAx] factors F B L R m t N x y) (hj : Γ ⊢[PRAAx] lt j N)
    (ih : Γ ⊢[PRAAx] matEq (matMul (matMul L (matSum F j x t) m t t) R m t m) (matSum B j y m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (matMul L (matSum F (succ j) x t) m t t) R m t m)
      (matSum B (succ j) y m) m m := by
  have e := matEq_trans (matMul_congr_right (Γ := Γ) L m t t (matSum_succ F j x t))
    (matMul_add_right L _ _ m t t)
  refine matEq_trans (matMul_congr_left R m t m e) ?_
  refine matEq_trans (matMul_add_left _ _ R m t m) ?_
  exact matEq_trans (matAdd_congr_matEq ih (factors_at h hj)) (matEq_symm (matSum_succ B j y m))

theorem factors_sum {F B : PTm 2} {L R m t N x y : PTm n}
    (h : Γ ⊢[PRAAx] factors F B L R m t N x y) (j : PTm n) :
    Γ ⊢[PRAAx] le j N ⟶
      matEq (matMul (matMul L (matSum F j x t) m t t) R m t m) (matSum B j y m) m m := by
  ipra_binduct j using [subst_matEq,subst_matMul,subst_matSum]
  · refine .impI ?_
    refine matEq_trans (matMul_congr_left R m t m (matMul_congr_right L m t t (matSum_zero F x t))) ?_
    refine matEq_trans (matMul_congr_left R m t m (matMul_zero_right m t t L)) ?_
    exact matEq_trans (matMul_zero_left m t m R) (matEq_symm (matSum_zero B y m))
  · ipra_step [ih] with [h] using [subst_factors,subst_matEq,subst_matMul,subst_matSum]
    exact .impI (factors_step h.wk Prf.hyp0 (ih.wk.impE (le_of_lt Prf.hyp0)))

theorem factors_average {F B : PTm 2} {L R m t N x y : PTm n}
    (h : Γ ⊢[PRAAx] factors F B L R m t N x y) :
    Γ ⊢[PRAAx] matEq (matMul (matMul L (matAvg F N x t) m t t) R m t m)
      (matAvg B N y m) m m := by
  let a := reciprocal (natCode N)
  refine matEq_trans (matMul_congr_left R m t m (scaleMat_mul_left a L _ m t t)) ?_
  exact matEq_trans (scaleMat_mul_right a _ R m t m)
    (scaleMat_congr_matEq (rationalEq_refl a) ((factors_sum h N).impE (le_refl _)))

#print axioms factors_average

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
