import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardTerms

/-! Sum the masked transpose identity at each coordinate of the lifted row. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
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

theorem dual_coordinate (p F S P R d U N i K J : PTm 1) (T : PTm 2) (C : PTm 3) (x l : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p x))
    (hk : Γ ⊢[PRAAx] le (inst1 K x) (succ (inst1 P x)))
    (hl : Γ ⊢[PRAAx] lt l (inst1 F x))
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ (inst1 d x)) (inst1 i x) (inst1 N x))
        (inst1 N x) ≐ inst1 d x)
    (eq : Γ ⊢[PRAAx] axis p F S P R d U N i J C x) :
    let B := LiftSubst.matrix p F S P R d U N
    let q := pw (inst1 p x) (inst1 K x)
    Γ ⊢[PRAAx] entry (weightedVector (dualWeight T p K d U J) (fixedColumn C i) q
      (inst1 F x) (inst1 J x) x) l ≐
      entry (scalarVector q (inst1 F x) (multiplicity (inst1 d x) (inst1 N x) (inst1 i x))
        (weightedVector (factors T p K J) (fixedRow B i) q (inst1 F x) (inst1 J x) x)) l := by
  intro B q
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) (inst1 K x)
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans
    (Prf.eqTrans ?_ (scalar_vector_at _ _ _ _ _ hl).eqSymm)
  refine Prf.eqTrans ?_ (rem_mul_congr (Common.pos_of_one_le pos) (.eqRefl _)
    (rem_eq_of_eq_rem (Common.pos_of_one_le pos) (weighted_vector_at _ _ _ _ _ _ _ hl)).eqSymm)
  refine rem_sum_factor _ _ _ _ _ _ _ pos ?_
  unfold q
  ipra_enter [hj] with [hp,hk,degree,hl] using [subst_inst1,Fermat.subst_prime,totalDegree,
    subst_degreeCounts,subst_multiplicity]
  exact dual_summand p F S P R d U N i K J T C _ _ _ hp hk hl degree (eq.allOpen.wk.impE hj)

#print axioms dual_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
