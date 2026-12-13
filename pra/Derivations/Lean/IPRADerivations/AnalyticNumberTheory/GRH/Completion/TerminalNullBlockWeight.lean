import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlocks

/-! The price of the combined list is exactly the sum of the incident block weights. In particular adding more edges does not change the accounting for earlier ones. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord lift_monic_word_lt)
open TerminalJetResidueProducts (zeroCoordinates subst_zeroCoordinates)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blockBody : PTm 2 := weight (entry (sndT (var 1)) (var 0)) (succ (fstT (var 1)))

def blockWeight (h B N : PTm n) := ap2 (sumF blockBody) N (pairT h B)
ipra_subst blockWeight

theorem block_succ (h B u : PTm n) :
    Γ ⊢[PRAAx] blockWeight h B (succ u) ≐ blockWeight h B u + weight (entry B u) (succ h) := by
  refine (sum_succ' blockBody u (pairT h B)).eqTrans (congrAdd (.eqRefl _) ?_)
  ipra_eval [blockBody,subst_weight]

private theorem increment (h N B u : PTm n) (hu : Γ ⊢[PRAAx] lt u N) :
    let F := flatten h N B
    Γ ⊢[PRAAx] weight F (succ h*succ u) ≐ weight F (succ h*u) + weight (entry B u) (succ h) := by
  intro F
  refine (congrAp2 (sumF weightBody) (mul_succ (succ h) u) (.eqRefl F)).eqTrans
    ((sum_split weightBody (succ h*u) (succ h) F).eqTrans (congrAdd (.eqRefl _) ?_))
  apply sum_congr_bounded
  ipra_enter [hi] with [hu] using [F,subst_flatten,subst_entry]
  ipra_scope i sh Δ shifting [h,N,B,u]
  refine (inst2_offB_pair weightBody i (succ h'*u') (flatten h' N' B')).eqTrans ?_
  simp only [weight_at]
  exact flatten_at _ _ _ _ _ hu hi

private theorem prefix_weight (h N B u : PTm n) (hu : Γ ⊢[PRAAx] le u N) :
    Γ ⊢[PRAAx] weight (flatten h N B) (succ h*u) ≐ blockWeight h B u := by
  ipra_induct_upto u using [subst_weight,subst_flatten,subst_blockWeight]
  · unfold weight blockWeight
    ipra_rw [mul_zero,sum_zero,sum_zero]
  · ipra_step [ih,hi] with [hu] using [subst_weight,subst_flatten,subst_blockWeight]
    ipra_scope i sh Δ shifting [h,N,B]
    exact (increment h' N' B' i (lt_of_lt_of_le hi hu)).eqTrans
      ((congrAdd ih (.eqRefl _)).eqTrans (block_succ h' B' i).eqSymm)

theorem flatten_weight (h N B : PTm n) :
    Γ ⊢[PRAAx] weight (flatten h N B) (succ h*N) ≐ blockWeight h B N :=
  prefix_weight h N B N (le_refl _)

#print axioms block_succ
#print axioms flatten_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
