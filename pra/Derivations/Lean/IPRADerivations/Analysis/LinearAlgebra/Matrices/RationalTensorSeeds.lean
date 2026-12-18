import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFirstHit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSeedCoverage
import IPRADerivations.Combinatorics.WeightedTests.MatrixTuplePowerAction

/-! # Seed columns for tuples with at least one marked place

Reorder the rows of the tensor projector by the filtered enumeration
of invertible matrices. Columns stay in tensor order. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
  (total args toPower total_power permutes_power subst_total subst_args)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (complement complement_count rank_permuted)
open RationalIdempotentBasis (rank subst_rank trace)
open RationalMatrixAlgebra (identityMat matMul subst_matMul)
open RationalPermutationMatrix (matrix subst_matrix)
open RationalTensorPower (aggregate subst_aggregate nested aggregate_idempotent)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q d A C D m f : PTm n}

def tensorSeeds (q d f A C : PTm n) :=
  let N := total q d f
  matMul (matrix toPower N (args q d f)) (aggregate A C (total q d one) f) N N N

ipra_subst tensorSeeds [subst_matMul,subst_matrix,subst_args,subst_total,subst_aggregate]

theorem tensorSeeds_rank (A C d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    let m := total q d one
    Γ ⊢[PRAAx] rank (tensorSeeds q d f A C) (total q d f) ≐ rank (aggregate A C m f) (pw m f) := by
  intro m
  let N := total q d f
  refine (rank_permuted _ _ (sym N) (pivots N) (permutes_power d f hq)).eqTrans ?_
  change Γ ⊢[PRAAx] rank (aggregate A C m f) (total q d f) ≐ _
  ipra_rw [total_power d f hq] using [subst_rank]

theorem aggregate_count (f : PTm n) (h : Γ ⊢[PRAAx] nested A C m) :
    let N := pw m f
    let P := aggregate A C m f
    Γ ⊢[PRAAx] rank (complement P N) N + rank P N ≐ N := by
  intro N P
  have idem := aggregate_idempotent f h
  exact complement_count (identityMat N) P N _ (sym N) (pivots N) idem (trace idem)

theorem tensorSeeds_cover (hq : Γ ⊢[PRAAx] le two q) (h : Γ ⊢[PRAAx] nested A C (total q d one)) :
    let m := total q d one
    let N := pw m f
    let P := aggregate A C m f
    (Γ ⊢[PRAAx] le (D*rank (complement P N) N) N) →
    (Γ ⊢[PRAAx] covers D (total q d f) (rank (tensorSeeds q d f A C) (total q d f))) := by
  intro m N P loss
  ipra_rw [tensorSeeds_rank A C d f hq,total_power d f hq] using [subst_covers]
  unfold covers
  have eq := aggregate_count f h
  ipra_le sl loss with 𝔞 D * natEq eq

#print axioms tensorSeeds_rank
#print axioms tensorSeeds_cover

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
