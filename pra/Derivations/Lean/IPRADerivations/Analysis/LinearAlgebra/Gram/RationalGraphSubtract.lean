import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Subtracting two graph corrections

The two corrections use the same outer factors. Subtraction therefore
changes only the inner coefficients, leaving the common term J intact. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd matNeg matAdd_congr_matEq matAdd_comm matAdd_assoc)
open RationalLocalExceptional (matNeg_eq_scaleMat scaleMat_add)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq
  matMul_sub_left matMul_sub_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem neg_add (A B m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matNeg (matAdd A B m k) m k)
      (matAdd (matNeg A m k) (matNeg B m k) m k) m k :=
  matEq_trans (matNeg_eq_scaleMat _ m k) (matEq_trans (scaleMat_add _ A B m k)
    (matEq_symm (matAdd_congr_matEq (matNeg_eq_scaleMat A m k) (matNeg_eq_scaleMat B m k))))

theorem add_pair (A B C D m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matAdd A B m k) (matAdd C D m k) m k)
      (matAdd (matAdd A C m k) (matAdd B D m k) m k) m k := by
  have swap := matEq_trans (matEq_symm (matAdd_assoc (Γ := Γ) B C D m k))
    (matEq_trans (matAdd_congr_matEq (matAdd_comm B C m k) (matEq_refl D m k))
      (matAdd_assoc C B D m k))
  exact matEq_trans (matAdd_assoc A B _ m k)
    (matEq_trans (matAdd_congr_matEq (matEq_refl A m k) swap) (matEq_symm (matAdd_assoc A C _ m k)))

theorem sub_pair (A B C D m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (matAdd A B m k) (matAdd C D m k) m k)
      (matAdd (matSub A C m k) (matSub B D m k) m k) m k :=
  matEq_trans (matAdd_congr_matEq (matEq_refl _ m k) (neg_add C D m k)) (add_pair A B _ _ m k)

theorem sub_add (A B C m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub A (matAdd B C m k) m k) (matSub (matSub A B m k) C m k) m k :=
  matEq_trans (matAdd_congr_matEq (matEq_refl A m k) (neg_add B C m k))
    (matEq_symm (matAdd_assoc A _ _ m k))

theorem graph_subtract {A B C J R L L' T T' S r s d : PTm n}
    (hx : Γ ⊢[PRAAx] matEq (matSub A B d d)
      (matAdd J (matAdd (matMul (transpose R r d) L d r d) (matMul T S d s d) d d) d d) d d)
    (hy : Γ ⊢[PRAAx] matEq C
      (matAdd B (matAdd (matMul (transpose R r d) L' d r d) (matMul T' S d s d) d d) d d) d d) :
    Γ ⊢[PRAAx] matEq (matSub A C d d)
      (matAdd J (matAdd (matMul (transpose R r d) (matSub L L' r d) d r d)
        (matMul (matSub T T' d s) S d s d) d d) d d) d d := by
  refine matEq_trans (matSub_congr_matEq (matEq_refl A d d) hy)
    (matEq_trans (sub_add A B _ d d) (matEq_trans (matSub_congr_matEq hx (matEq_refl _ d d)) ?_))
  refine matEq_trans (matAdd_assoc J _ _ d d) (matAdd_congr_matEq (matEq_refl J d d) ?_)
  exact matEq_trans (sub_pair _ _ _ _ d d) (matEq_symm (matAdd_congr_matEq
    (matMul_sub_right _ L L' d r d) (matMul_sub_left T T' S d s d)))

#print axioms sub_pair
#print axioms sub_add
#print axioms graph_subtract

end LeanProofs.IPRA.Analysis.RationalMetricGraph
