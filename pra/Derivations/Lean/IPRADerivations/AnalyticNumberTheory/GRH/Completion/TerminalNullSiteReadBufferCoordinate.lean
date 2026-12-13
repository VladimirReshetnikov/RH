import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadBuffer

/-! Recover the requested coefficient even when the sample calculation uses a wider vector. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Signum (sg)
open Totatives (sg_lt sg_le)
open GaussianRationalHorner (qmul subst_qmul evaluate subst_evaluate)
open GaussianRationalFiniteSum (sum subst_sum)
open MinorSite (localLeft subst_localLeft subst_polynomial subst_degree)
open SourceEvaluation (liftedCoefficient liftedBody lifted_body_at retainedData subst_retainedData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem buffer_coordinate (p k J W L X D s j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt j J)
    (h : Γ ⊢[PRAAx] matchesLeft p k L X D s) :
    Γ ⊢[PRAAx] qAgrees p k (visibleNat (entry (buffer (pw p k) J W L D s) j))
      (liftedCoefficient (pw p k) J W j X D s) := by
  refine coordinate_agrees bufferWeight bufferBody liftedBody _ _ _ _ _ _ _ hp hj ?_
  ipra_enter [hi] with [hp] using [subst_prime,subst_retainedSize,subst_retainedData,
    subst_bufferData,subst_pairT]
  refine q_agree_congr (visible_congr (congrMul (buffer_weight_at _ _ _ _ _ _ _)
    (entry_congr (buffer_column_at _ _ _ _ _ _ _) (.eqRefl _))).eqSymm)
    (lifted_body_at _ _ _ _ _ _ _ _).eqSymm ?_
  exact weighted_term hp (h.allOpen.wk.impE hi) (q_agree_self _ _ hp)

theorem buffer_interpolation (p k F J W L X D s j Q : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hw : Γ ⊢[PRAAx] le one W)
    (hj : Γ ⊢[PRAAx] lt j F) (wide : Γ ⊢[PRAAx] le F J) (hs : Γ ⊢[PRAAx] lt s Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (hi : Γ ⊢[PRAAx] SourceEvaluation.leftIntegral p X D s)
    (h : Γ ⊢[PRAAx] matchesLeft p k L X D s) :
    Γ ⊢[PRAAx] qAgrees p k (visibleNat (entry (buffer (pw p k) J W L D s) j))
      (SourceEvaluation.interpolation W j (MinorLift.bound D (retainedBase D Q) F Q) X D s) := by
  have hj' := lt_of_lt_of_le hj wide
  refine q_agree_trans hp (buffer_coordinate _ _ _ _ _ _ _ _ _ hp hj' h) ?_
  exact q_agree_congr (.eqRefl _) (SourceEvaluation.interpolation_eq_retained W j F Q X D s hw hj hs ok).eqSymm
    (SourceEvaluation.lifted_coefficient_agrees p k J W j X D s hp hj' hi)

#print axioms buffer_coordinate
#print axioms buffer_interpolation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
