import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrobeniusAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFormScalar
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDifferentProduct

/-! # Comparing the trace with a Frobenius pairing

Twist the multiplication pairing by conjugation on the left.
It then has the same adjoint identities as the trace. Their ratio
commutes with every basis matrix, so it is a regular scalar. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockAlgebraDeterminant (inRegAlg_iff_comm_basis)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (isStarAlg subst_isStarAlg inRegAlg basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h H : PTm n}

def multiplicationPair (E H h : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift h) ⟶
    matEq (matMul (Syn.shift H) (entry (Syn.shift E) (var 0)) (Syn.shift h) (Syn.shift h) (Syn.shift h))
      (matMul (transpose (entry (Syn.shift E) (var 0)) (Syn.shift h) (Syn.shift h))
        (Syn.shift H) (Syn.shift h) (Syn.shift h) (Syn.shift h)) (Syn.shift h) (Syn.shift h))

ipra_subst multiplicationPair [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matMul,subst_transpose,subst_entry]

def twist (C H h : PTm n) := matMul (transpose C h h) H h h h
ipra_subst twist [subst_matMul,subst_transpose]

theorem different_scalar (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (pair : Γ ⊢[PRAAx] multiplicationPair E H h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (twist C H h) h)) :
    Γ ⊢[PRAAx] inRegAlg E a h (formScalar (twist C H h) (basisTraceGram E C h) h) := by
  apply (inRegAlg_iff_comm_basis _ _ _ _ star.andE₁).iffMpr
  ipra_enter [hi] with [star,pair,nz] using [subst_matEq,subst_matMul,subst_entry,
    subst_formScalar,subst_twist,subst_basisTraceGram,subst_isStarAlg,subst_multiplicationPair,
    subst_nonzero,subst_determinant]
  refine form_commute nz (frobenius_action star.andE₂.andE₁ ?_) (trace_action star hi)
  ipra_elim pair at (var 0) with [hi] using [multiplicationPair,subst_matEq,subst_matMul,subst_transpose,subst_entry]

#print axioms different_scalar

end LeanProofs.IPRA.Analysis.RationalMetricGraph
