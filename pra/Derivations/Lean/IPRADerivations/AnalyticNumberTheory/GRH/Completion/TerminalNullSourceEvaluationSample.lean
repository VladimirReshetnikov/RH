import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationReading
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetSamples

/-! The filtered sample has the lifted interpolation expansion on retained words and vanishes off them. -/

set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open Primes (prime)
open VectorJet (samples samples_at filtered)
open GaussianRationalFubini (columnFirst)
open MinorLift (square fullData transform horizon retained_expansion)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {Δ : List (Fm PTm 1)} (a : FamilyNetwork 1)

def sample (H b l v : PTm 1) := entry (inst2 (VectorJet.samples a H b) v (var 0)) l

theorem sample_agrees (H b l v : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (hl : Δ ⊢[PRAAx] lt l a.degree)
    (fit : Δ ⊢[PRAAx] a.fullFits v) :
    let m := succ (MinorLift.horizon a)
    Δ ⊢[PRAAx] qAgrees a.p (succ H) (visibleNat (sample a H b l v))
      (columnFirst square (pw a.degree a.Q) (pw m a.Q)
        (fullData (MinorLift.transform a H b l) a.records a.fullBase v m a.Q)) := by
  intro m
  unfold sample
  rw [VectorJet.samples_at]
  refine q_agree_congr (visible_congr (entry_congr ?_ (.eqRefl _))).eqSymm (.eqRefl _)
    (retained_expansion a H b l v hp hl)
  refine (sel_one (eqb_of_eq (first_rejected_end a.Q a.fullBase a.records v fit))).eqTrans ?_
  exact HeckeColengthResidueAlgebra.product_congr _ _ _ (.eqRefl _) (a.scan_retained_eq H v)

theorem sample_zero (H b l v : PTm 1) (hl : Δ ⊢[PRAAx] lt l a.degree)
    (bad : Δ ⊢[PRAAx] neg (firstRejected a.Q a.fullBase a.records v ≐ a.Q)) :
    Δ ⊢[PRAAx] sample a H b l v ≐ zero := by
  unfold sample
  rw [VectorJet.samples_at]
  refine (entry_congr (sel_zero (eqb_of_ne bad)) (.eqRefl _)).eqTrans ?_
  refine (sequence_decode zero hl).eqTrans ?_
  simp only [inst2,PTm.subst_zero]
  exact .eqRefl _

#print axioms sample_agrees
#print axioms sample_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
