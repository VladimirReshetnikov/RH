import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardSparse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstVanish

/-! Use the total degree and exact re-encoding together to mask the transposed source weights. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (substitutedExponent totalDegree)
open MinorSubst (degreeWord subst_degreeWord)
open VectorJet (rowVector factors fixedRow fixed_row_at fixedColumn fixed_column_at)
open HeckeColengthResidueSums (scalarVector scalar_vector_at subst_scalarVector coordinateBody coordinate_body_at)
open TerminalJetResidueProducts (rem_sum_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def code (d U j : PTm n) :=
  let A := degreeCounts (succ d) j U
  pairT (substitutedExponent A (succ d) U) (totalDegree A U)
ipra_subst code [substitutedExponent,totalDegree,subst_degreeCounts]

def mask (d U j : PTm n) :=
  eqb (code d U j) (pairT j d) * multiplicity d U j
ipra_subst mask [subst_eqb,subst_code,subst_multiplicity]

theorem weight_split (d U j : PTm n) :
    Γ ⊢[PRAAx] (degreeWord d U j d ⋏ mask d U j ≐ multiplicity d U j) ⋎
      (neg (degreeWord d U j d) ⋏ mask d U j ≐ zero) := by
  ipra_cases (eq_or_ne (code d U j) (pairT j d)) as [e,ne]
  · refine .orI₁ (.andI (.andI ?_ ?_) ((congrMul (eqb_of_eq e) (.eqRefl _)).eqTrans (one_mul _)))
    · exact ((fst_pair _ _).eqSymm.eqTrans (congrFst e)).eqTrans (fst_pair _ _)
    · exact ((snd_pair _ _).eqSymm.eqTrans (congrSnd e)).eqTrans (snd_pair _ _)
  · refine .orI₂ (.andI (.impI (ne.wk.impE ?_)) (mul_eq_zero_of_left (eqb_of_ne ne)))
    exact congrPairT Prf.hyp0.andE₁ Prf.hyp0.andE₂

def dualWeight (T : PTm 2) (p K d U J : PTm 1) : PTm 2 :=
  let x := var 1
  mask (inst1 d x) (inst1 U x) (var 0) * factors T p K J

theorem dual_weight_at (T : PTm 2) (p K d U J : PTm 1) (j x : PTm n) :
    inst2 (dualWeight T p K d U J) j x =
      mask (inst1 d x) (inst1 U x) j * inst2 (factors T p K J) j x := by
  simp only [dualWeight,inst2,PTm.subst_mul,subst_mask,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

#print axioms weight_split
#print axioms dual_weight_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
