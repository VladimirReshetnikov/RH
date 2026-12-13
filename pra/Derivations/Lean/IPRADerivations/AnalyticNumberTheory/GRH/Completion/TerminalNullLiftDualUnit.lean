import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualBasic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationRing

/-! A degree-zero expansion consists of the single constant term with coefficient one. -/

set_option autoImplicit false
set_option maxHeartbeats 1130000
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

def singleton (p F S H P : PTm n) :=
  count P ≐ one ⋏ exponent P zero ≐ zero ⋏ vector P zero ≐ unit (liftPacket p F S H)
ipra_subst singleton [subst_count,subst_exponent,subst_vector,subst_unit,subst_liftPacket]

theorem initial_singleton (p F S H : PTm n) :
    Γ ⊢[PRAAx] singleton p F S H (initial p F S H) := by
  have e := LiftSubst.initial_term (Γ := Γ) p F S H
  exact .andI (LiftSubst.count_make _ _ _) (.andI
    ((congrFst e).eqTrans (fst_pair _ _)) ((congrSnd e).eqTrans (snd_pair _ _)))

theorem singleton_product (p F S H P Q : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] singleton p F S H P) (g : Γ ⊢[PRAAx] singleton p F S H Q) :
    Γ ⊢[PRAAx] singleton p F S H (product p F S H P Q) := by
  have hi := le_congr (.eqRefl _) h.andE₁.eqSymm (le_refl one)
  have hj := le_congr (.eqRefl _) g.andE₁.eqSymm (le_refl one)
  have e := LiftSubst.product_exponent p F S H P Q zero zero hi hj
  have v := LiftSubst.product_vector p F S H P Q zero zero hi hj
  ipra_rw [mul_zero,zero_add] at e using [subst_exponent]
  ipra_rw [mul_zero,zero_add] at v using [subst_vector]
  refine .andI ((LiftSubst.product_count _ _ _ _ _ _).eqTrans
    ((congrMul h.andE₁ g.andE₁).eqTrans (one_mul _))) (.andI ?_ ?_)
  · exact e.eqTrans ((congrAdd g.andE₂.andE₁ h.andE₂.andE₁).eqTrans (zero_add _))
  · exact v.eqTrans ((product_congr _ _ _ g.andE₂.andE₂ h.andE₂.andE₂).eqTrans
      (SlotEvaluation.unit_square _ _ _ _ hp hF))

theorem singleton_expansion (p F S H M d U A N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] totalDegree A N ≐ zero ⟶ singleton p F S H (expansion p F S H M d U A N) := by
  ipra_induct_upto N (by unfold singleton; trivial) using [totalDegree,subst_singleton,subst_expansion]
  · refine .impI ?_
    ipra_rw [LiftSubst.expansion_zero] using [subst_singleton]
    exact initial_singleton _ _ _ _
  · ipra_step [ih,_hi] with [hp,hF] using [totalDegree,subst_singleton,subst_expansion,subst_prime]
    ipra_scope i sh Δ shifting [A]
    refine .impI ?_
    have e := (degree_succ (Γ := (totalDegree A' (succ i) ≐ zero) :: Δ) A' i).eqSymm.eqTrans Prf.hyp0
    have last := le_antisymm (le_congr (.eqRefl _) e (le_add_left _ _)) (zero_le _)
    have first := le_antisymm (le_congr (.eqRefl _) e (le_add_right _ _)) (zero_le _)
    ipra_rw [LiftSubst.expansion_succ,last,LiftSubst.power_zero] using
      [subst_singleton,subst_product,LiftSubst.subst_power]
    exact singleton_product _ _ _ _ _ _ hp.wk hF.wk (ih.wk.impE first) (initial_singleton _ _ _ _)

#print axioms initial_singleton
#print axioms singleton_product
#print axioms singleton_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
