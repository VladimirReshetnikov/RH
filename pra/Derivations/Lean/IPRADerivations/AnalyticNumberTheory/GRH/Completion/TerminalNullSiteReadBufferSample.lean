import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadBuffer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteSpacedSample

/-! Evaluate the auxiliary polynomial by summing the retained action at the same point. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceValue (X D s u : PTm n) :=
  MinorSite.value (entry X s) (diagram D s) (radix D s) (count D s) u
ipra_subst sourceValue [MinorSite.subst_value,subst_diagram,subst_radix,subst_count]

theorem buffer_sample (p k J W L X D s t F Q : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hw : Γ ⊢[PRAAx] le one W)
    (hs : Γ ⊢[PRAAx] lt s Q) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (room : Γ ⊢[PRAAx] lt (W * bound D (retainedBase D Q) F Q) J)
    (h : Γ ⊢[PRAAx] matchesLeft p k L X D s) :
    Γ ⊢[PRAAx] qAgrees p k (visibleNat (value J (buffer (pw p k) J W L D s) t))
      (sourceValue X D s (visibleNat (pw t W))) := by
  let c := count D s
  let A := action (entry X s) (diagram D s) (radix D s) c (visibleNat (pw t W))
  have hd := MinorSite.valid_at D Q s ok hs
  have obs : Γ ⊢[PRAAx] sourceValue X D s (visibleNat (pw t W)) ≐
      sum MinorSubst.compactBody (retainedSize D s) (compactActionData A c) :=
    (MinorSubst.compact_action _ _ (MinorSite.action_valid _ _ _ _ _ hd)).eqTrans
      (GaussianRationalFiniteSum.sum_index_congr MinorSubst.compactBody
        (MinorSite.action_count _ _ _ _ _) (.eqRefl _))
  refine q_agree_congr (.eqRefl _) obs.eqSymm ?_
  refine sample_weighted bufferWeight bufferBody MinorSubst.compactBody _ _ _ _ _ _ _ hp ?_
  unfold A c
  ipra_enter [hi] with [hd,hp,hw,hs,room] using [subst_prime,subst_bufferData,subst_action,
    subst_compactActionData,subst_visibleNat,subst_diagram,subst_count,subst_radix,subst_retainedSize,
    subst_fillingValid,subst_entry,subst_bound,subst_retainedBase]
  ipra_scope i sh Δ shifting [p,k,J,W,L,X,D,s,t,F,Q]
  have fit := lt_of_le_of_lt (mul_le_mul_left W' (SourceEvaluation.retained_degree_bound D' F' Q' s' i hs hi)) room
  ipra_rw [buffer_weight_at,buffer_column_at,MinorSite.summand _ _ _ _ _ _ hd hi,
    ← TerminalFillingPolynomialProduct.filling_polynomial_value] using
      [subst_qAgrees,subst_qmul,subst_visibleNat,subst_value]
  exact weighted_term hp (h.allOpen.wk.impE hi) (spaced_sample _ _ _ _ _ _ _ _ hp hw fit)

#print axioms buffer_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
