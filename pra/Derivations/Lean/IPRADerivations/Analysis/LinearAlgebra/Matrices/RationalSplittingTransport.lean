import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrimeSplitting
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # Carrying a splitting along a change of basis

Keep the polynomial data t fixed. An intertwiner with a rational
left inverse reflects both trivial values of the projector, so the
same t resolves the target. The inverse need not be integral. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalPrimeSplitting

open_ipra


open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockKrylov (split_block split_commutes split_idempotent split_intertwine)
open RationalBlockTriangular (matMul_zero_left matMul_zero_right)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a K A m h t B J d P Q X : PTm n}

private theorem reflect_value
    (sec : Γ ⊢[PRAAx] matEq (matMul J B d d d) (identityMat d) d d)
    (link : Γ ⊢[PRAAx] matEq (matMul B P d d d) (matMul Q B d d d) d d)
    (fixed : Γ ⊢[PRAAx] matEq (matMul X B d d d) (matMul B X d d d) d d)
    (eq : Γ ⊢[PRAAx] matEq Q X d d) : Γ ⊢[PRAAx] matEq P X d d := by
  have e := ipra_chain matEq_trans [link, matMul_congr_left B d d d eq, fixed]
  exact ipra_chain matEq_trans [matEq_symm (matMul_inverse_pair_left P d sec),
    matMul_congr_right J d d d e, matMul_inverse_pair_left X d sec]

theorem resolved_transport (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (out : Γ ⊢[PRAAx] resolved E a A m h t)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a m m h B)
    (sec : let d := m*h
      Γ ⊢[PRAAx] matEq (matMul J B d d d) (identityMat d) d d)
    (act : let d := m*h
      Γ ⊢[PRAAx] matEq (matMul K B d d d) (matMul B A d d d) d d) :
    Γ ⊢[PRAAx] resolved E a K m h t := by
  ipra_obtain ⟨hc,_,_,_,live,proper⟩ := out
  have link := split_intertwine alg hc hb (matEq_symm act)
  refine .andI hc (.andI (split_block alg hc mem)
    (.andI (split_idempotent _ _ _ _ _) (.andI (split_commutes alg hc mem) (.andI ?_ ?_))))
  · exact .impI (live.wk.impE (reflect_value sec.wk link.wk
      (matEq_trans (matMul_zero_left _ _ _ _) (matEq_symm (matMul_zero_right _ _ _ _))) Prf.hyp0))
  · exact .impI (proper.wk.impE (reflect_value sec.wk link.wk
      (matEq_trans (matMul_id_left _ _ _) (matEq_symm (matMul_id_right _ _ _))) Prf.hyp0))

#print axioms resolved_transport

end LeanProofs.IPRA.Analysis.RationalPrimeSplitting
