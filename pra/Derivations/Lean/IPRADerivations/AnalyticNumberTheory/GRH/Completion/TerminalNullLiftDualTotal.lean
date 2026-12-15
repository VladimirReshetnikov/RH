import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualFlip
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualMoveComponent
import IPRADerivations.Combinatorics.Multinomial.Predecessors

/-! Compute the contribution of each occupied input digit and sum by the multinomial recurrence. -/

set_option autoImplicit false
set_option maxHeartbeats 1460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Combinatorics.Multinomial (modeBody mode_at mode_zero word_modes_total)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  scalarVector subst_scalarVector scalar_vector_at coordinateBody coordinate_body_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries product_congr)
open Primes (prime)
open Fermat (subst_prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (substitutedExponent totalDegree)
open MinorSubst (degreeWord subst_degreeWord)
open ReplayLinear (multiplicity subst_multiplicity)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LiftSubst (count subst_count exponent subst_exponent vector subst_vector initial subst_initial
  product subst_product expansion subst_expansion expanded subst_expanded coeff subst_coeff)
open private exponent_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open VectorGrid (read_row read_column)
open TerminalJetResidueProducts (rem_sum_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def subtotal (p F S H M d N U a b i : PTm n) :=
  let P := expanded p F S H M d U N (lower d a i)
  weightedVector termWeight termVector (pw p (succ H)) F U (termData p F S H P M d U i b)
ipra_subst subtotal [subst_expanded,subst_lower,subst_weightedVector,subst_termData]

theorem branch_sum (p F S H M d N U a b i l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] lt l F) :
    let q := pw p (succ H)
    let x := datum p F S H M d N U a b l
    Γ ⊢[PRAAx] rem (inst2 (oB branches) i (pairT U x)) q ≐
      rem (previous d N a i * entry (subtotal p F S H M d N U a b i) l) q := by
  intro q x
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  have pos := Common.pos_of_one_le hq
  refine (congrAp2 remF (oB_at _ _ _ _) (.eqRefl q)).eqTrans ?_
  refine Prf.eqTrans ?_ (rem_mul_congr pos (.eqRefl _)
    (rem_eq_of_eq_rem pos (weighted_vector_at _ _ _ _ _ _ _ hl)).eqSymm)
  refine rem_sum_factor _ _ _ _ _ _ _ hq ?_
  unfold x q
  ipra_enter [_hj] with [hp,hF,hl] using [subst_prime,subst_datum,subst_termData,subst_expanded,
    subst_previous,subst_lower]
  exact branch_term _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hl

theorem branch_row (p F S H M d N U a b i l k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] lt l F)
    (wa : Γ ⊢[PRAAx] degreeWord d N a (succ k)) (wb : Γ ⊢[PRAAx] degreeWord d U b (succ k))
    (room : Γ ⊢[PRAAx] le (succ k) d) (hi : Γ ⊢[PRAAx] lt i N) :
    let q := pw p (succ H)
    let x := datum p F S H M d N U a b l
    Γ ⊢[PRAAx] rem (inst2 (oB branches) i (pairT U x)) q ≐
      rem (entry (component p F S H M d N U a b) l * inst2 modeBody i (pairT (succ d) (pairT a N))) q := by
  intro q x
  refine (branch_sum p F S H M d N U a b i l hp hF hl).eqTrans (congrAp2 remF ?_ (.eqRefl q))
  refine (mul_comm _ _).eqTrans (Prf.eqTrans ?_ (congrMul (.eqRefl _) (mode_at (succ d) a N i)).eqSymm)
  ipra_cases (zero_or_succ (digitAt d N a i)) as [z,s] with [hp,hF,wa,wb,room,hi]
  · unfold previous
    ipra_rw [active_of_zero _ _ _ _ z,mode_zero (succ d) a N i z]
    ipra_ring
  · exact congrMul (entry_congr (component_step _ _ _ _ _ _ _ _ _ _ _ _ hp hF wa wb room hi
      (Common.one_le_of_pos s)).eqSymm (.eqRefl _)) (.eqRefl _)

theorem branch_total (p F S H M d N U a b l k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] lt l F)
    (wa : Γ ⊢[PRAAx] degreeWord d N a (succ k)) (wb : Γ ⊢[PRAAx] degreeWord d U b (succ k))
    (room : Γ ⊢[PRAAx] le (succ k) d) :
    Γ ⊢[PRAAx] rem (boxSum branches N U (datum p F S H M d N U a b l)) (pw p (succ H)) ≐
      entry (scaled p F S H M d N U a b) l := by
  refine Prf.eqTrans ?_ (scalar_vector_at _ _ _ _ _ hl).eqSymm
  refine Prf.eqTrans ?_ (congrAp2 remF ((congrMul (.eqRefl _) (word_modes_total _ _ _ _ wa room)).eqTrans
    (mul_comm _ _)) (.eqRefl _))
  refine rem_sum_factor _ _ _ _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) ?_
  ipra_enter [hi] with [hp,hF,hl,wa,wb,room] using [subst_prime,subst_degreeWord,subst_datum,
    subst_component,subst_entry]
  exact branch_row _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hl wa wb room hi

#print axioms branch_sum
#print axioms branch_row
#print axioms branch_total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
