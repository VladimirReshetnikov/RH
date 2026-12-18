import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCenteredGrid
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutedCells
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCosetWidth

/-! # Identify the centered grid in the coordinates of a single coset -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalPermutationSum (contract subst_contract)
open RationalArgmin (rationalEq)
open RationalCenteredFrame (repeatedGrid subst_repeatedGrid)
open RationalCoordinateProjection (permutedCells subst_permutedCells permuted_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P Q : PTm 2} {q p r k f R z i j : PTm n}

def gridPermutation (P Q : PTm 2) (q p r k f R z : PTm n) :=
  let M := middleOrder q p k f
  let h := M*(R*(q*p))
  contract P Q h z ⋏ (cosetSize q p r k f ≐ h) ⋏
    permutedCells P (cosetBlock q p r k f) (repeatedGrid q p R M) h z

ipra_subst gridPermutation [subst_middleOrder,subst_contract,subst_cosetSize,subst_permutedCells,
  subst_cosetBlock,subst_repeatedGrid]

theorem gridPermutation_at (h : Γ ⊢[PRAAx] gridPermutation P Q q p r k f R z)
    (hi : Γ ⊢[PRAAx] lt i (middleOrder q p k f*(R*(q*p))))
    (hj : Γ ⊢[PRAAx] lt j (middleOrder q p k f*(R*(q*p)))) :
    Γ ⊢[PRAAx] rationalEq (cell (cosetBlock q p r k f) (inst2 P i z) (inst2 P j z))
      (cell (repeatedGrid q p R (middleOrder q p k f)) i j) :=
  permuted_at h.andE₂.andE₂ hi hj

#print axioms gridPermutation_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
