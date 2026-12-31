import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBorderIntertwining
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowStabilizer
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Adjoining identity blocks to a row stabilizer

View a fixed array of rows as an intertwiner with the identity action
on the left. Appending further copies of the same array preserves
the congruence at the original precision. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockMatrices (blockDiagMat)
open RationalKroneckerProduct (matKron_id_append)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s Q U h A : PTm n}

theorem fixesRows_border (V : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] fixesRows p s (blockMetric Q U h) (U*h) A (U*h)) :
    Γ ⊢[PRAAx] fixesRows p s (blockMetric Q (U+V) h) ((U+V)*h)
      (blockDiagMat A (identityMat (V*h)) (U*h) (V*h)) ((U+V)*h) := by
  have dim : Γ ⊢[PRAAx] (U+V)*h ≐ U*h+V*h := by ipra_ring
  ipra_rw [dim] using [subst_fixesRows]
  have e : Γ ⊢[PRAAx] intertwinesAt p s (blockMetric Q U h) (identityMat (U*h)) A (U*h) (U*h) :=
    transAt hp f (eqAt hp (matEq_symm (matMul_id_left _ _ _)))
  have a := intertwines_rows hp (matKron_id_append Q U V h h)
    (intertwines_border (blockMetric Q V h) (V*h) (V*h) hp e)
  unfold intertwinesAt at a
  exact transAt hp a (eqAt hp (matEq_trans (matMul_congr_left _ _ _ _
    (matEq_symm (matEq_identityMat_blockDiag (U*h) (V*h)))) (matMul_id_left _ _ _)))

#print axioms fixesRows_border

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
