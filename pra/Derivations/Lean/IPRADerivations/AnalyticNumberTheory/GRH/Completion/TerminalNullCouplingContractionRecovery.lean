import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingContractionEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSampleSeparation

/-! An identity at the lifted assignments recovers every requested output coefficient modulo the degree power. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)
open LiftDual (projected subst_projected)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  coordinateBody coordinate_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem recover_contraction (p F S H M d N U i : PTm 1) (R : PTm 3) (J W x t l P : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p x)) (hl : Γ ⊢[PRAAx] lt l (inst1 F x))
    (hW : Γ ⊢[PRAAx] lt (pw (succ (inst1 d x)) (inst1 N x) * inst1 d x) W)
    (hP : Γ ⊢[PRAAx] bounded P (pw (succ (inst1 d x)) (inst1 N x) * inst1 d x))
    (hi : Γ ⊢[PRAAx] lt (inst1 i x) W)
    (hen : Γ ⊢[PRAAx] le (VectorGrid.depth (inst1 d x) W zero) (succ (inst1 H x))) :
    let q := pw (inst1 p x) (succ (inst1 H x))
    let B := matrix p F S H M d N U
    let m := pw (inst1 p x) (inst1 d x)
    (∀ z : PTm n,
      let X := assignment q (inst1 F x) (inst1 M x) (inst1 d x) (inst1 N x) z (inst1 U x)
      Γ ⊢[PRAAx] readSource p F S H d U R J x t X ≐ eval q (inst1 F x) P z) →
    (Γ ⊢[PRAAx] rem (contraction d U i R B J t x l) m ≐
      rem (entry (coeff q (inst1 F x) P (inst1 i x)) l) m) := by
  intro q B m agrees
  refine (congrAp2 remF (contraction_function_at d U i R B J x t l).eqSymm (.eqRefl m)).eqTrans ?_
  refine sample_separate (contractionFunction d U R B) _ _ _ W (pairT J (pairT (pairT x t) l)) _ P _ _ (inst1 i x)
    hp hl hP hW hi hen ?_
  exact (evaluation_contraction p F S H M d N U R J W x t l _ hp hl hW).eqTrans
    (entry_congr (agrees _) (.eqRefl _))

#print axioms recover_contraction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
