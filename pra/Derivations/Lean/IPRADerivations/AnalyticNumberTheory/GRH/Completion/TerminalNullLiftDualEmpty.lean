import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialAxis

/-! The scaled transpose identity at total degree zero, including empty alphabets. -/

set_option autoImplicit false
set_option maxHeartbeats 1240000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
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

def component (p F S H M d N U a b : PTm n) :=
  coeff (pw p (succ H)) F (expanded p F S H M d U N a) b
ipra_subst component [subst_coeff,subst_expanded]

def scaled (p F S H M d N U a b : PTm n) :=
  scalarVector (pw p (succ H)) F (multiplicity d N a) (component p F S H M d N U a b)
ipra_subst scaled [subst_scalarVector,subst_multiplicity,subst_component]

def balanced (p F S H M L d N U a b : PTm n) :=
  scaled p F S H M d N U a b ≐ scaled p F S H L d U N b a
ipra_subst balanced [subst_scaled]

theorem empty_index (d N a : PTm n) (w : Γ ⊢[PRAAx] degreeWord d N a zero) :
    Γ ⊢[PRAAx] a ≐ zero := by
  refine w.andE₁.eqSymm.eqTrans (sum_zero_of_bounded _ _ _ ?_)
  ipra_enter [hi] with [w] using [subst_degreeWord,subst_pairT,subst_degreeCounts]
  refine (exponent_body_at _ _ _).eqTrans (mul_eq_zero_of_left ?_)
  exact le_antisymm (le_congr (.eqRefl _) w.andE₂ (coordinate_bound _ _ _ hi)) (zero_le _)

theorem empty_component (p F S H M d N U a b l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (wa : Γ ⊢[PRAAx] degreeWord d N a zero) (wb : Γ ⊢[PRAAx] degreeWord d U b zero)
    (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (component p F S H M d N U a b) l ≐
      rem (entry (unit (liftPacket p F S H)) l) (pw p (succ H)) := by
  let A := expanded p F S H M d U N a
  have e : Γ ⊢[PRAAx] singleton p F S H A :=
    (singleton_expansion p F S H M d U _ N hp hF).impE wa.andE₂
  refine (LiftSubst.coeff_at _ _ A _ _ hl).eqTrans (congrAp2 remF ?_ (.eqRefl _))
  ipra_rw [e.andE₁,LiftSubst.partial_succ,LiftSubst.partial_zero,zero_add,
    eqb_of_eq (e.andE₂.andE₁.eqTrans (empty_index _ _ _ wb).eqSymm),one_mul,e.andE₂.andE₂] using
    [LiftSubst.subst_partialSum,subst_entry]

theorem empty_balance (p F S H M L d N U a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (wa : Γ ⊢[PRAAx] degreeWord d N a zero) (wb : Γ ⊢[PRAAx] degreeWord d U b zero) :
    Γ ⊢[PRAAx] balanced p F S H M L d N U a b := by
  have ea := (multinomial_empty _ _).impE wa.andE₂
  have eb := (multinomial_empty _ _).impE wb.andE₂
  have e : Γ ⊢[PRAAx] component p F S H M d N U a b ≐ component p F S H L d U N b a := by
    refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
    ipra_enter [hl] with [hp,hF,wa,wb] using [subst_prime,subst_degreeWord,subst_component,subst_entry]
    exact (empty_component _ _ _ _ _ _ _ _ _ _ _ hp hF wa wb hl).eqTrans
      (empty_component _ _ _ _ _ _ _ _ _ _ _ hp hF wb wa hl).eqSymm
  unfold balanced scaled ReplayLinear.multiplicity
  ipra_rw [e,ea,eb] using [subst_scalarVector]

#print axioms empty_index
#print axioms empty_component
#print axioms empty_balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
