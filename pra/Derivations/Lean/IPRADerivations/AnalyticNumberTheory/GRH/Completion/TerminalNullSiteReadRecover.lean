import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadBufferSample
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadBufferCoordinate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteRecoveryNode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteWeightsTable

/-! At the separating point, the site sample determines every requested interpolation coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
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
open MinorSite (diagram subst_diagram radix subst_radix count subst_count action subst_action)
open TerminalFillingProductAction (fillingValid subst_fillingValid compactActionData
  subst_compactActionData subst_retainedFillingCount)
open MinorLift (bound subst_bound)
open GaussianRationalSyntheticDivision (qmul_congr)
open MinorAxis (setup subst_setup)
open MinorSource (active subst_active)
open MinorSite (subst_valid)
open VectorGrid (depth depth_lower)
open SourceEvaluation (interpolation left_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem matches_weights (p k T D Q b z s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] setup T D Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] matchesLeft p k (leftWeights p k T D Q b z s) (active T D Q b (visibleNat z)) D s := by
  unfold matchesLeft
  ipra_enter [hi] with [hp,h,ok,hs] using [subst_active,subst_visibleNat,subst_leftWeights,
    subst_prime,subst_setup,subst_valid,subst_retainedSize,subst_localLeft]
  exact left_weights_at _ _ _ _ _ _ _ _ _ hp h ok hs hi

theorem coefficient_at_node (p k F J W T D Q b z s A j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hw : Γ ⊢[PRAAx] le one W)
    (h : Γ ⊢[PRAAx] setup T D Q) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (hs : Γ ⊢[PRAAx] lt s Q) (hj : Γ ⊢[PRAAx] lt j F)
    (wide : Γ ⊢[PRAAx] le F J)
    (room : Γ ⊢[PRAAx] lt (W * bound D (retainedBase D Q) F Q) J) :
    let X := active T D Q b (visibleNat z)
    let u := succ (depth k J zero)
    let L := leftWeights p u T D Q b z s
    let B := buffer (pw p u) J W L D s
    let t := siteNode p k F J A B
    (Γ ⊢[PRAAx] qAgrees p u (visibleNat (value F A t)) (sourceValue X D s (visibleNat (pw t W)))) →
    (Γ ⊢[PRAAx] qAgrees p k (visibleNat (entry A j))
      (interpolation W j (bound D (retainedBase D Q) F Q) X D s)) := by
  intro X u L B t sample
  have left := matches_weights p u T D Q b z s hp h ok hs
  have read := buffer_sample p u J W L X D s t F Q hp hw hs ok room left
  have eq := recover p k F J A B j hp hj wide (q_agree_trans hp sample (q_agree_symm hp read))
  refine q_agree_trans hp (visible_of_rem _ _ _ _ hp eq) ?_
  exact q_agree_mono hp (le_trans (depth_lower k J zero) (le_succ_self _))
    (buffer_interpolation p u F J W L X D s j Q hp hw hj wide hs ok
      (left_integral _ _ _ _ _ _ _ hp h ok hs) left)

#print axioms matches_weights
#print axioms coefficient_at_node

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
