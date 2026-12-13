import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearSampleMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridSlotRows

/-! The twisted matrix and slot monomials obey the same evaluation test at every natural point. -/

set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)
open VectorJet (fixedRow fixed_row_at)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sample_coordinate {Δ : List (Fm PTm 1)} (B : PTm 3) (i l J z q F : PTm 1)
    (hl : Δ ⊢[PRAAx] lt l F) :
    Δ ⊢[PRAAx] rem (VectorGrid.value (rowB (VectorGrid.projection B l)) J (pairT i (var 0)) z) q ≐
      entry (weightedVector (sampleWeights z) (fixedRow B i) q F J (var 0)) l := by
  refine Prf.eqTrans ?_ (weighted_vector_at _ _ _ _ _ _ _ hl).eqSymm
  refine congrAp2 remF (sum_congr_bounded _ _ _ _ _ ?_) (.eqRefl _)
  ipra_enter [_hj]
  refine (LiftSubst.grid_monomial _ _ _ _).eqTrans (Prf.eqTrans ?_ (coordinate_body_at _ _ _ _ _).eqSymm)
  refine (congrMul (VectorGrid.read_row _ _ _ _) (.eqRefl _)).eqTrans ?_
  change _ ⊢[PRAAx] _ ≐ inst2 (sampleWeights z) (var 0) (var 1) *
    entry (inst2 (fixedRow B i) (var 0) (var 1)) (Syn.shift l)
  simp only [VectorGrid.projection_at,sample_weights_at,fixed_row_at,MinorLift.substitute_slot,Syn.shift]
  exact mul_comm _ _

theorem twist_at_point {Δ : List (Fm PTm 1)} (p F S H A M d U N i J l z : PTm 1)
    (hp : Δ ⊢[PRAAx] prime p) (hl : Δ ⊢[PRAAx] lt l F)
    (hJ : Δ ⊢[PRAAx] lt (pw (succ d) U * d * N) J) :
    let q := pw p (succ H)
    let B := LiftSubst.matrix p F S H M d U N
    let X := LiftSubst.images p F S H (LiftSubst.assignment q F M d U z N) (succ d) N
    Δ ⊢[PRAAx] rem (VectorGrid.value (rowB (VectorGrid.projection (twist p F S H A B) l))
      J (pairT i (var 0)) z) q ≐ rem (entry (inst2 (twisted p F S H A X) i (var 0)) l) q := by
  intro q B X
  have hF := le_trans (Common.one_le_succ l) hl
  have eq := sample_coordinate (twist p F S H A B) i l J z q F hl
  have tv := twisted_matrix p F S H A M d U N i J z hp hF hJ
  exact (rem_eq_of_eq_rem (Common.pos_pw (Common.pos_of_two_le hp.andE₁) (succ H))
    (eq.eqTrans (entry_congr tv (.eqRefl l))).eqSymm).eqSymm

theorem twist_slot_rows {K : PRAModel} {v : K.V} (p F S H A M d U N m J l z : PTm 1)
    (hp : prime p ∈ theory K v) (hl : lt l F ∈ theory K v)
    (hJ : lt (pw (succ d) U * d * N) J ∈ theory K v) :
    let q := pw p (succ H)
    let B := LiftSubst.matrix p F S H M d U N
    let X := LiftSubst.images p F S H (LiftSubst.assignment q F M d U z N) (succ d) N
    VectorGrid.slotRows (theory K v) (twist p F S H A B) (twisted p F S H A X) l m J q z := by
  intro q B X i _
  have ctx := prepend hp (prepend hl (prepend hJ (by simp [Uses] : Uses (theory K v) [])))
  exact close (maximal K v) ctx
    (twist_at_point p F S H A M d U N i J l z (item ctx 0) (item ctx 1) (item ctx 2))

#print axioms sample_coordinate
#print axioms twist_at_point
#print axioms twist_slot_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
