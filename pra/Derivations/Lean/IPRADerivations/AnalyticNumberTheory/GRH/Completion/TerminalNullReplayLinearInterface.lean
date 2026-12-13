import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearTest
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationFilling

/-! Read the vector test as the lifted product of the labelled slot minors. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinate_body_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon subst_fillingPolynomial subst_fillingHorizon)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open VectorJet (combine weights weights_at residue)
open LiftSubst (images images_at)
open TerminalJetDivisibility (coefficient)
open SlotEvaluation (filling_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem residue_as_lift (q A d r i : PTm n) :
    Γ ⊢[PRAAx] residue q (fstT (coefficient A r d i)) ≐ integerLift q (coefficient A r d i) := by
  have eq := congrFst (congrFst (GaussianTranslatedNonconstant.recode_eq _
    (filling_coefficient_canonical (Γ := Γ) A (succ d) r i)))
  exact congrAdd (congrFst eq.eqSymm) (congrMul (.eqRefl _) (congrSnd eq.eqSymm))

theorem reading (p F S H X U N R V r : PTm 1) (x : PTm n) :
    let d := traceHeightSum V r r
    let A := inst1 (slotFilling N R V r) x
    let b := succ (inst1 d x)
    Γ ⊢[PRAAx] weightedVector (weights p (succ H) (slotScalar N R V r))
      (images p F S H X (succ d) U) (pw (inst1 p x) (succ (inst1 H x))) (inst1 F x)
      (succ (fillingHorizon A b (inst1 r x))) x ≐ SlotEvaluation.value (inst1 p x) (inst1 F x) (inst1 S x)
      (inst1 H x) (inst1 X x) b (inst1 U x) (fillingPolynomial A b (inst1 r x)) (fillingHorizon A b (inst1 r x)) := by
  unfold SlotEvaluation.value
  dsimp only
  refine packed_vectors_eq_of_entries (inst1 F x) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] using [subst_entry,subst_weightedVector,SlotEvaluation.subst_data,subst_fillingPolynomial,subst_fillingHorizon,subst_inst1]
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans
    (Prf.eqTrans ?_ (weighted_vector_at _ _ _ _ _ _ _ hl).eqSymm)
  refine congrAp2 remF (sum_congr_bounded _ _ _ _ _ ?_) (.eqRefl _)
  ipra_enter [hi] using [SlotEvaluation.subst_data,subst_fillingPolynomial,subst_fillingHorizon,subst_inst1]
  refine (coordinate_body_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (SlotEvaluation.coord _ _ _ _ _ _ _ _ _ _ _).eqSymm)
  have hs (t : PTm 1) (y : PTm (n+2)) : inst1 (succ t) y = succ (inst1 t y) := rfl
  refine congrMul ?_ (entry_congr ?_ (.eqRefl _))
  · simp only [weights_at,slot_scalar_at,hs]
    exact residue_as_lift _ _ _ _ _
  · simp only [images_at,hs]
    exact .eqRefl _

theorem slot {Δ : List (Fm PTm 1)} (p F S H X Q N R V r : PTm 1)
    (hp : Δ ⊢[PRAAx] prime p) (hF : Δ ⊢[PRAAx] le one F)
    (layout : Δ ⊢[PRAAx] slotLayout Q N R V r) :
    Δ ⊢[PRAAx] combine p (succ H) F (slotTerms N R V r) (slotScalar N R V r)
      (images p F S H X (succ (traceHeightSum V r r)) (slotCount Q N)) ≐
      ReplaySource.filling p F S H X (slotFilling N R V r) r := by
  have e := reading (Γ := Δ) p F S H X (slotCount Q N) N R V r (var 0)
  simp only [slot_inst] at e
  exact e.eqTrans (filling_value p F S H X (traceHeightSum V r r) (slotCount Q N)
    (slotFilling N R V r) r hp hF (slot_labels Q N R V r layout)
    (le_congr (.eqRefl _) (slot_boxes N R V r) (le_refl _)))

#print axioms residue_as_lift
#print axioms reading
#print axioms slot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
