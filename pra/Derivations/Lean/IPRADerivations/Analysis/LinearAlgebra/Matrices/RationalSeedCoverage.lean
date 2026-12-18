import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelMoments
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSeedProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankZeroProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitLift
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularRank

/-! # Coefficient bounds from a lower bound on the fraction of retained columns

At scale D the admissible codimension is at most one D-th of the
ambient dimension. The estimate survives lifting to either factor
and taking the two-sided orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalArgmin (eq_le)
open RationalDivision (rationalEq_of_eq)
open RationalEnergyComparison (rescale_upper)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (selectedRank rank_add_of_zero_product)
open RationalMatrixAlgebra (identityMat)
open Simultaneous (total args total_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D N M r t q p d f W j : PTm n}

namespace Regular

def covers (D N r : PTm n) := le (D*N) (D*r+N)
ipra_subst covers

theorem covers_identity (D N : PTm n) :
    Γ ⊢[PRAAx] covers D N (selectedRank (identityMat N) (identityMat N) N N) := by
  unfold covers
  ipra_rw [RationalIndependentColumns.rank_identity]
  exact le_add_right _ _

#print axioms covers_identity

theorem covers_of_fraction (hm : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] covers D M r) (lift : Γ ⊢[PRAAx] le (N*r) (M*t)) :
    Γ ⊢[PRAAx] covers D N t := by
  unfold covers at h ⊢
  apply Common.mul_cancel_le hm
  ipra_le 𝔞 N * sl h + 𝔞 D * sl lift

theorem loss_of_covers (h : Γ ⊢[PRAAx] covers D N r) (fit : Γ ⊢[PRAAx] le (t+r) N) :
    Γ ⊢[PRAAx] le (D*t) N := by
  unfold covers at h
  ipra_le sl h + 𝔞 D * sl fit

def coversOrbit (D q p d f W j : PTm n) :=
  let N := total q p d f
  covers D N (selectedRank (identityMat N) (orbit W N j (args q p d f)) N (j*N*N))

theorem coversOrbit_of_fraction (hm : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] covers D M r) (lift : Γ ⊢[PRAAx] fractionAtLeast q p d f W j r M) :
    Γ ⊢[PRAAx] coversOrbit D q p d f W j :=
  covers_of_fraction hm h lift

end Regular

open Regular (coversOrbit ideal_complement loss_of_covers kernel_rank)

theorem ProjectionData.coefficients_of_coverage (P : ProjectionData n) {b : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] coversOrbit (two*pw b (num 8)) q p d f W j) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] (P.fromSeeds W j N u).coefficientTests N u b := by
  intro N u
  have proj := ideal_complement (Γ := Γ) W j N u
  have fit := rank_add_of_zero_product (sym N) (pivots N) (sym N) (pivots N) proj.andE₂
  have tr := kernel_rank hq hp proj.andE₁ (P.fromSeeds_model W j d f hq hp)
  refine .andI (P.fromSeeds_central W j d f hq hp) (.andI (P.fromSeeds_idempotent W j d f hq hp) ?_)
  exact rescale_upper (total_pos d f hq hp)
    (le_congr (.eqRefl _) (Common.mul_one_right N).eqSymm (loss_of_covers h fit))
    (eq_le (rationalEq_of_eq tr))

#print axioms Regular.coversOrbit_of_fraction
#print axioms ProjectionData.coefficients_of_coverage

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
