import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualEmpty

/-! Detect a failed transpose equality only when both indices encode the current degree. -/

set_option autoImplicit false
set_option maxHeartbeats 910000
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

def key (d N U a b : PTm n) := pairT (ReplayLinear.code d N a) (ReplayLinear.code d U b)
ipra_subst key [ReplayLinear.subst_code]

def target (a b k : PTm n) := pairT (pairT a k) (pairT b k)
ipra_subst target

def errorTerm (p F S H M L d N U a b k : PTm n) :=
  eqb (key d N U a b) (target a b k) *
    monus one (eqb (scaled p F S H M d N U a b) (scaled p F S H L d U N b a))
ipra_subst errorTerm [subst_key,subst_target,subst_scaled,subst_eqb]

theorem code_word (d N a k : PTm n) (e : Γ ⊢[PRAAx] ReplayLinear.code d N a ≐ pairT a k) :
    Γ ⊢[PRAAx] degreeWord d N a k :=
  .andI (((fst_pair _ _).eqSymm.eqTrans (congrFst e)).eqTrans (fst_pair _ _))
    (((snd_pair _ _).eqSymm.eqTrans (congrSnd e)).eqTrans (snd_pair _ _))

theorem balance_of_error (p F S H M L d N U a b k : PTm n)
    (wa : Γ ⊢[PRAAx] degreeWord d N a k) (wb : Γ ⊢[PRAAx] degreeWord d U b k)
    (z : Γ ⊢[PRAAx] errorTerm p F S H M L d N U a b k ≐ zero) :
    Γ ⊢[PRAAx] balanced p F S H M L d N U a b := by
  have eq : Γ ⊢[PRAAx] key d N U a b ≐ target a b k :=
    congrPairT (congrPairT wa.andE₁ wa.andE₂) (congrPairT wb.andE₁ wb.andE₂)
  unfold errorTerm at z
  ipra_rw [eqb_of_eq eq,one_mul] at z
  exact Common.eq_of_eqb_compl_zero z

theorem error_of_balance (p F S H M L d N U a b k : PTm n)
    (h : Γ ⊢[PRAAx] degreeWord d N a k ⟶ degreeWord d U b k ⟶ balanced p F S H M L d N U a b) :
    Γ ⊢[PRAAx] errorTerm p F S H M L d N U a b k ≐ zero := by
  ipra_cases (eq_or_ne (key d N U a b) (target a b k)) as [yes,no] with [h]
  · have wa := code_word _ _ _ _ (((fst_pair _ _).eqSymm.eqTrans (congrFst yes)).eqTrans (fst_pair _ _))
    have wb := code_word _ _ _ _ (((snd_pair _ _).eqSymm.eqTrans (congrSnd yes)).eqTrans (snd_pair _ _))
    exact mul_eq_zero_of_right (Common.eqb_compl_zero_of_eq ((h.impE wa).impE wb))
  · exact mul_eq_zero_of_left (eqb_of_ne no)

#print axioms code_word
#print axioms balance_of_error
#print axioms error_of_balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
