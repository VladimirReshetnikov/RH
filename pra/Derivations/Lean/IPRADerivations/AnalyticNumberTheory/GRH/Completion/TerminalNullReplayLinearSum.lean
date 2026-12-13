import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearDot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearAssignment

/-! Recover the charged coordinate of the dot product by summing the selected terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1170000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (linearIndex subst_linearIndex linear_index_lt volume subst_volume)
open VectorGrid (read_row read_column)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LiftSubst (pointTerm point_term assignment assignment_coordinate)
open MinorSubst (slotSite slotHeight slotOrdinal subst_slotSite subst_slotHeight subst_slotOrdinal)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open Primes (prime)
open Fermat (subst_prime)
open HeckeColengthCarryCoefficientSum (dotBody dotData subst_dotData dot_body_at carryDotSum)
open HeckeColengthPackedMinor (modulus width)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficients (p F S H Y C X Q b m : PTm n) :=
  matrix Q b m F (rows p F S H Y C X Q b m)
ipra_subst coefficients [subst_matrix,subst_rows]

theorem select_term (p F S H Y C X Q b m i d z l a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q b)) (ha : Γ ⊢[PRAAx] lt a m)
    (hl : Γ ⊢[PRAAx] lt l F) :
    let L := rows p F S H Y C X Q b m
    let q := pw p (succ H)
    Γ ⊢[PRAAx] rem (inst2 (oB evaluated) a
      (pairT (volume Q b m) (pairT (data b m i (entry L i) l) (pairT d z)))) q ≐
      rem (ReplaySource.charge C b i * inst2 dotBody a (args p F S H Y X Q b m i d z l)) q := by
  intro L q
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) (succ H)
  have dot := dot_term p F S H Y X Q b m i d z l a hp hF hi ha hl
  refine Prf.eqTrans ?_ (rem_mul_congr pos (.eqRefl _) (rem_eq_of_eq_rem pos dot)).eqSymm
  refine congrAp2 remF ?_ (.eqRefl _)
  refine (evaluated_row Q b m i (entry L i) l d z a hi ha).eqTrans ?_
  refine (congrMul (rows_at _ _ _ _ _ _ _ _ _ _ _ _ _ hi ha hl) (.eqRefl _)).eqTrans ?_
  ipra_ring

theorem assignment_sum (p F S H Y C X Q b m i d z l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q b)) (hl : Γ ⊢[PRAAx] lt l F) :
    let q := pw p (succ H)
    let A := coefficients p F S H Y C X Q b m
    Γ ⊢[PRAAx] entry (entry (assignment q F A d (volume Q b m) z (slotCount Q b)) i) l ≐
      rem (ReplaySource.charge C b i * ap2 (sumF dotBody) m (args p F S H Y X Q b m i d z l)) q := by
  intro q A
  refine (assign_at q F Q b m (rows p F S H Y C X Q b m) d z i l hi hl).eqTrans ?_
  refine TerminalJetResidueProducts.rem_sum_factor _ _ _ _ _ _ _
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) ?_
  dsimp only [q]
  ipra_enter [ha] with [hp,hF,hi,hl] using [subst_prime,subst_slotCount,subst_volume,
    subst_args,subst_data,subst_rows,subst_entry,ReplaySource.subst_charge]
  exact select_term _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hi ha hl

#print axioms select_term
#print axioms assignment_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
