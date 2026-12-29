import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorComparison

/-! # Transporting a mean between cut systems

A rectangular map intertwining two shifts by the same nonzero scalar
also intertwines the underlying operators. Thus transport of the two
cut operators suffices for transport of the mean. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalBlockTriangular (matAdd matAdd_comm)
open RationalDivision (positive_nonzero reciprocal)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat matEq_scaleMat_reciprocal)
open RationalMatrixTraceAndProjectors (matSub matSub_eq_of_add)
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C c m u : PTm n}
  {G A T S R e G' A' T' S' R' e' : PTm n}

private theorem recover_shift (hc : Γ ⊢[PRAAx] nonzero c)
    (h : Γ ⊢[PRAAx] matEq R (matAdd (identityMat m) (scaleMat c e m m) m m) m m) :
    Γ ⊢[PRAAx] matEq e (scaleMat (reciprocal c) (matSub R (identityMat m) m m) m m) m m :=
  matEq_scaleMat_reciprocal hc (matEq_symm
    (matSub_eq_of_add (matEq_trans h (matAdd_comm _ _ _ _)) (matEq_refl (identityMat m) m m)))

theorem intertwine_shift (hc : Γ ⊢[PRAAx] nonzero c)
    (outer : Γ ⊢[PRAAx] matEq R' (matAdd (identityMat m) (scaleMat c e' m m) m m) m m)
    (inner : Γ ⊢[PRAAx] matEq R (matAdd (identityMat u) (scaleMat c e u u) u u) u u)
    (rc : Γ ⊢[PRAAx] matEq (matMul R' C m m u) (matMul C R m u u) m u) :
    Γ ⊢[PRAAx] matEq (matMul e' C m m u) (matMul C e m u u) m u := by
  refine matEq_trans (matMul_congr_left C m m u (recover_shift hc outer))
    (matEq_trans ?_ (matEq_symm (matMul_congr_right C m u u (recover_shift hc inner))))
  ipra_mat_expr [rc]

theorem intertwine_cut_mean (outer : Γ ⊢[PRAAx] cutSystem G' A' T' S' e' c m)
    (inner : Γ ⊢[PRAAx] cutSystem G A T S e c u)
    (tc : Γ ⊢[PRAAx] matEq (matMul T' C m m u) (matMul C T m u u) m u)
    (sc : Γ ⊢[PRAAx] matEq (matMul S' C m m u) (matMul C S m u u) m u) :
    Γ ⊢[PRAAx] matEq (matMul e' C m m u) (matMul C e m u u) m u := by
  ipra_obtain ⟨_,_,_,_,_,hc,_,ts'⟩ := outer
  ipra_obtain ⟨_,_,_,_,_,_,_,ts⟩ := inner
  refine intertwine_shift (positive_nonzero hc) ts' ts ?_
  ipra_mat_mul [sc,tc]

#print axioms intertwine_shift
#print axioms intertwine_cut_mean

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
