import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianKroneckerGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassNativeDimension

/-! The integral entries used by the lattice charts are preserved
by the Kronecker product. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKronecker

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open SpreadNeighborIntegral (integral subst_integer subst_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m p : PTm n}

theorem integers {C D : PTm n} (hp : Γ ⊢[PRAAx] le one p) (u : Γ ⊢[PRAAx] integral C m)
    (v : Γ ⊢[PRAAx] integral D p) : Γ ⊢[PRAAx] integral (kron C D m p m p) (p*m) := by
  ipra_enter [hi,hj] with [hp,u,v] using [subst_integer,subst_cell,subst_kron,subst_integral]
  ipra_rw [read _ _ hi hj] using [subst_integer]
  unfold product
  exact SpreadNeighborIntegralProduct.multiply (SpreadNeighborResidueMatrix.entry u (outer hp hi) (outer hp hj))
    (SpreadNeighborResidueMatrix.entry v (inner _ hp) (inner _ hp))

#print axioms integers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKronecker
