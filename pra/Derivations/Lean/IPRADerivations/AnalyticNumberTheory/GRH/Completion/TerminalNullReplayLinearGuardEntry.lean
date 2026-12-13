import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardMask

/-! Recover every transposed coordinate at the common order from equality on homogeneous words. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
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

theorem masked_entry (p F S P R d U N i j l K : PTm n) (C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le K (succ P))
    (hl : Γ ⊢[PRAAx] lt l F)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i N) N ≐ d) :
    let q := pw p (succ P)
    let B := LiftSubst.coeff q F (LiftSubst.expanded p F S P R d U N i) j
    (Γ ⊢[PRAAx] degreeWord d U j d ⟶ scalarVector q F (multiplicity d N i) B ≐
      scalarVector q F (multiplicity d U j) C) →
    (Γ ⊢[PRAAx] rem (mask d U j * entry C l) (pw p K) ≐
      rem (multiplicity d N i * entry B l) (pw p K)) := by
  intro q B h
  refine VectorGrid.lower (Common.pos_of_two_le hp.andE₁) hk ?_
  ipra_cases (weight_split d U j) as [yes,no] with [h,degree,hl]
  · refine (congrAp2 remF (congrMul yes.andE₂ (.eqRefl _)) (.eqRefl _)).eqTrans ?_
    exact (scalar_vector_at _ _ _ _ _ hl).eqSymm.eqTrans
      ((entry_congr (h.impE yes.andE₁).eqSymm (.eqRefl _)).eqTrans (scalar_vector_at _ _ _ _ _ hl))
  · have z := LiftSubst.expanded_off_degree p F S P R d U N i j degree no.andE₁
    have e := (entry_congr z (.eqRefl l)).eqTrans (sequence_decode zero hl)
    simp only [inst2,PTm.subst_zero] at e
    exact congrAp2 remF ((mul_eq_zero_of_left no.andE₂).eqTrans (mul_eq_zero_of_right e).eqSymm)
      (.eqRefl _)

theorem change_term (q z a b u v : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] rem (a*u) q ≐ rem (b*v) q) :
    Γ ⊢[PRAAx] rem (a*z*u) q ≐ rem (b*(z*v)) q := by
  refine (congrAp2 remF (show Γ ⊢[PRAAx] a*z*u ≐ z*(a*u) by ipra_ring) (.eqRefl q)).eqTrans ?_
  exact (rem_mul_congr (Common.pos_of_one_le hq) (.eqRefl (rem z q)) h).eqTrans
    (congrAp2 remF (by ipra_ring) (.eqRefl _))

#print axioms masked_entry
#print axioms change_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
