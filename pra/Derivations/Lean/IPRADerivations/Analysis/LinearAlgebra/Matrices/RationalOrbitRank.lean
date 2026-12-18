import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitIdeal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankRestriction

/-! # Rank bounds from an orthogonal projection

Every family fixed by the projector has rank at most the rank of
the projecting family. In particular the two-sided orbit has at
least as many independent columns as the initial family. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (total args)
open RationalDivision (rationalEq_of_eq)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns
open RationalMatrixAlgebra
open RationalOrthogonalBasis (natCode_inj)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G m X k Y j q p : PTm n}

namespace RationalIndependentColumns

theorem rank_selected_projector (X k : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m) :
    Γ ⊢[PRAAx] selectedRank G (selectedProjector G X m k) m m ≐ selectedRank G X m k := by
  have proj := selected_projector G X m k gs gp
  have tr := idempotent_trace G _ m gs gp proj.andE₁.andE₁
  exact natCode_inj (rationalEq_of_eq (tr.eqSymm.eqTrans proj.andE₂.andE₁))

theorem rank_of_fixed (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (fix : Γ ⊢[PRAAx] matEq (matMul (selectedProjector G X m k) Y m m j) Y m j) :
    Γ ⊢[PRAAx] le (selectedRank G Y m j) (selectedRank G X m k) :=
  le_congr (.eqRefl _) (rank_selected_projector X k gs gp) (rank_of_factor gs gp fix)

#print axioms rank_selected_projector
#print axioms rank_of_fixed

end RationalIndependentColumns

namespace RationalProjectedEnergy.Regular

theorem rank_orbit (S r d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] le (selectedRank (identityMat N) S N r)
      (selectedRank (identityMat N) (orbit S N r u) N (r*N*N)) :=
  rank_of_fixed (sym _) (pivots _) (ideal_fixes S r d f hq hp)

#print axioms rank_orbit

end RationalProjectedEnergy.Regular
end LeanProofs.IPRA.Analysis
