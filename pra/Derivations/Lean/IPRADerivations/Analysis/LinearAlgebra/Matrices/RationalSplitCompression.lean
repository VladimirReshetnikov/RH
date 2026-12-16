import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAverageMultiplication

/-! # Split a compressed sum termwise into a model and its error -/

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

open RationalBlockTriangular (matAdd matAdd_comm matAdd_assoc matAdd_zero_left subst_matAdd)

theorem shuffle (A B C D m t : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matAdd A B m t) (matAdd C D m t) m t)
      (matAdd (matAdd A C m t) (matAdd B D m t) m t) m t := by
  refine matEq_trans (matAdd_assoc _ _ _ m t) ?_
  refine matEq_trans ?_ (matEq_symm (matAdd_assoc _ _ _ m t))
  refine matAdd_congr_matEq (matEq_refl _ m t) ?_
  exact matEq_trans (matEq_symm (matAdd_assoc B C D m t)) (matEq_trans
    (matAdd_congr_matEq (matAdd_comm B C m t) (matEq_refl D m t)) (matAdd_assoc C B D m t))

def splitFactors (F E B : PTm 2) (L R m t N x y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (matMul (matMul (Syn.shift L) (inst2 F (var 0) (Syn.shift x))
      (Syn.shift m) (Syn.shift t) (Syn.shift t)) (Syn.shift R) (Syn.shift m) (Syn.shift t) (Syn.shift m))
      (matAdd (inst2 E (var 0) (Syn.shift y)) (inst2 B (var 0) (Syn.shift z))
        (Syn.shift m) (Syn.shift m)) (Syn.shift m) (Syn.shift m))

ipra_subst splitFactors [Syn.shift_subst,Syn.subst_shift]

theorem split_at {F E B : PTm 2} {L R m t N x y z j : PTm n}
    (h : Γ ⊢[PRAAx] splitFactors F E B L R m t N x y z) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (matMul (matMul L (inst2 F j x) m t t) R m t m)
      (matAdd (inst2 E j y) (inst2 B j z) m m) m m := by
  ipra_elim h at j with [hj] using [splitFactors,subst_matEq,subst_matMul,subst_matAdd,subst_inst2]

theorem split_step {F E B : PTm 2} {L R m t N x y z j : PTm n}
    (h : Γ ⊢[PRAAx] splitFactors F E B L R m t N x y z) (hj : Γ ⊢[PRAAx] lt j N)
    (ih : Γ ⊢[PRAAx] matEq (matMul (matMul L (matSum F j x t) m t t) R m t m)
      (matAdd (matSum E j y m) (matSum B j z m) m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (matMul L (matSum F (succ j) x t) m t t) R m t m)
      (matAdd (matSum E (succ j) y m) (matSum B (succ j) z m) m m) m m := by
  have e := matEq_trans (matMul_congr_right (Γ := Γ) L m t t (matSum_succ F j x t))
    (matMul_add_right L _ _ m t t)
  refine matEq_trans (matMul_congr_left R m t m e) ?_
  refine matEq_trans (matMul_add_left _ _ R m t m) ?_
  refine matEq_trans (matAdd_congr_matEq ih (split_at h hj)) ?_
  exact matEq_trans (shuffle _ _ _ _ m m) (matEq_symm
    (matAdd_congr_matEq (matSum_succ E j y m) (matSum_succ B j z m)))

theorem split_sum {F E B : PTm 2} {L R m t N x y z : PTm n}
    (h : Γ ⊢[PRAAx] splitFactors F E B L R m t N x y z) (j : PTm n) :
    Γ ⊢[PRAAx] le j N ⟶ matEq (matMul (matMul L (matSum F j x t) m t t) R m t m)
      (matAdd (matSum E j y m) (matSum B j z m) m m) m m := by
  ipra_binduct j using [subst_matEq,subst_matMul,subst_matSum,subst_matAdd]
  · refine .impI ?_
    refine matEq_trans (matMul_congr_left R m t m (matMul_congr_right L m t t (matSum_zero F x t))) ?_
    refine matEq_trans (matMul_congr_left R m t m (matMul_zero_right m t t L)) ?_
    refine matEq_trans (matMul_zero_left m t m R) (matEq_symm ?_)
    exact matEq_trans (matAdd_congr_matEq (matSum_zero E y m) (matSum_zero B z m))
      (matAdd_zero_left _ m m)
  · ipra_step [ih] with [h] using [subst_splitFactors,subst_matEq,subst_matMul,subst_matSum,subst_matAdd]
    exact .impI (split_step h.wk Prf.hyp0 (ih.wk.impE (le_of_lt Prf.hyp0)))

#print axioms split_sum

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
