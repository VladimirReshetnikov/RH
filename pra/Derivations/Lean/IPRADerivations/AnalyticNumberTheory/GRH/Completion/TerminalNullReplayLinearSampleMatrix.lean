import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearSamplePowers
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearTwist

/-! Multiplying every coefficient by one fixed lifted element multiplies the whole sample vector by that element. -/

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)
open LiftSubst (images images_at expanded uniform fixed_row pair_collected eval_expansion)
open VectorJet (fixedRow fixed_row_at)
open TerminalFillingTraceLabelCounts (degreeCounts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sample_matrix {Δ : List (Fm PTm 1)} (p F S H M d U N i J z : PTm 1)
    (hp : Δ ⊢[PRAAx] prime p) (hF : Δ ⊢[PRAAx] le one F)
    (hJ : Δ ⊢[PRAAx] lt (pw (succ d) U * d * N) J) :
    let q := pw p (succ H)
    let B := LiftSubst.matrix p F S H M d U N
    let X := images p F S H (LiftSubst.assignment q F M d U z N) (succ d) N
    Δ ⊢[PRAAx] weightedVector (sampleWeights z) (fixedRow B i) q F J (var 0) ≐ inst2 X i (var 0) := by
  intro q B X
  have h := pair_collected (sampleWeights z) (fixedRow B i) p (succ H) (succ H) F
    (expanded p F S H M d U N i) (var 0) J _ hp (le_refl _) (uniform p F S H M d U i N)
    hJ (fixed_row p F S H M d U N i J)
  refine h.eqTrans ((sample_action z q F _ _).eqTrans ?_)
  simp only [X,images_at,slot_inst]
  exact eval_expansion p F S H M d U (degreeCounts (succ d) i N) N z N (le_refl N) hp hF

theorem twist_sample {Δ : List (Fm PTm 1)} (p F S H A i J z : PTm 1) (B : PTm 3)
    (hp : Δ ⊢[PRAAx] prime p) (hF : Δ ⊢[PRAAx] le one F) :
    let q := pw p (succ H)
    Δ ⊢[PRAAx] weightedVector (sampleWeights z) (fixedRow (twist p F S H A B) i) q F J (var 0) ≐
      liftMul p F S H A (weightedVector (sampleWeights z) (fixedRow B i) q F J (var 0)) := by
  apply Prf.eqSymm
  refine lift_weighted _ _ _ _ _ _ _ _ _ _ _ _ hp hF ?_
  ipra_enter [_hj]
  refine .andI (.eqRefl _) ?_
  simp only [fixed_row_at,twist_at,MinorLift.substitute_slot,Syn.shift]
  exact .eqRefl _

theorem twisted_matrix {Δ : List (Fm PTm 1)} (p F S H A M d U N i J z : PTm 1)
    (hp : Δ ⊢[PRAAx] prime p) (hF : Δ ⊢[PRAAx] le one F)
    (hJ : Δ ⊢[PRAAx] lt (pw (succ d) U * d * N) J) :
    let q := pw p (succ H)
    let B := LiftSubst.matrix p F S H M d U N
    let X := images p F S H (LiftSubst.assignment q F M d U z N) (succ d) N
    Δ ⊢[PRAAx] weightedVector (sampleWeights z) (fixedRow (twist p F S H A B) i) q F J (var 0) ≐
      inst2 (twisted p F S H A X) i (var 0) := by
  intro q B X
  simp only [twisted_at,slot_inst]
  refine (twist_sample p F S H A i J z B hp hF).eqTrans ?_
  exact product_congr _ _ _ (.eqRefl A) (sample_matrix p F S H M d U N i J z hp hF hJ)

#print axioms sample_matrix
#print axioms twist_sample
#print axioms twisted_matrix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
