import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalMultiples

/-! # Differences of Gaussian natural points -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNaturalMultiples (signed_natural)
open GaussianRationalNaturalScale (naturalPoint)
open SourceCoefficientReductionSignedScalar (signed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem natural_signed (p : PTm n) : Γ ⊢[PRAAx] naturalPoint p ≐ signed p zero :=
  (signed_natural p).eqSymm

#print axioms natural_signed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qsub_congr qadd_congr)
open SourceCoefficientReductionSignedScalar (signed signed_neg signed_add signed_congr)
open SpreadNeighborCoefficientCount (natural_signed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem signed_difference (a b : PTm n) :
    Γ ⊢[PRAAx] qsub (naturalPoint a) (naturalPoint b) ≐ signed a b := by
  refine (qsub_congr (natural_signed _) (natural_signed _)).eqTrans ?_
  unfold qsub
  exact (qadd_congr (.eqRefl _) (signed_neg _ _)).eqTrans ((signed_add _ _ _ _).eqTrans
     (signed_congr (by ipra_ring)))

#print axioms signed_difference

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
