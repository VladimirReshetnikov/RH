import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEntryError
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEulerUpdate

/-! # Obtaining a matrix approximation from local scalar estimates

Each comparison may use a different witness for the scalar bounds. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPermutationMatrix

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open GaussianEuclideanDistanceName (fraction)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalL1 (scalarAbs)
open RationalArgmin (rationalLE)
open RationalDivision (subtract)
open RationalMatrixAlgebra (matMul)
open RationalMatrixMagnitude (entries_of_cells error_of_cells)

variable {M : PRAModel} {x : M.V} {N L S T K P Q : PTm 1}

def comparison (a b K P Q : PTm 1) :=
  rationalLE (scalarAbs a) (fraction K one) ⋏
    rationalLE (scalarAbs b) (fraction K one) ⋏
    rationalLE (scalarAbs (subtract a b)) (fraction P Q)

theorem approximation_of_cells (hq : le one Q ∈ theory M x)
    (cells : ∀ i j, lt i N ∈ theory M x → lt j N ∈ theory M x →
      comparison (cell T i j) (cell (matMul L S N N N) i j) K P Q ∈ theory M x) :
    approximation L S T N K P Q ∈ theory M x := by
  simp only [comparison,mem_and_iff] at cells
  simp only [approximation,mem_and_iff]
  exact ⟨hq,entries_of_cells fun i j hi hj => (cells i j hi hj).1,
    entries_of_cells fun i j hi hj => (cells i j hi hj).2.1,
    error_of_cells fun i j hi hj => (cells i j hi hj).2.2⟩

#print axioms approximation_of_cells

end LeanProofs.IPRA.Analysis.RationalPermutationMatrix
