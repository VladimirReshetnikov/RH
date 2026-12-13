import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstBlock

/-! Sparse multiplication commutes with evaluation in the monic algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1090000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries product_fold_zero product_fold_succ)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_product (p F S H P Q z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] eval q F (product p F S H P Q) z ≐
      liftMul p F S H (eval q F P z) (eval q F Q z) := by
  intro q
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  refine Prf.eqTrans ?_ (mul_eval p F S H (eval q F P z) Q z hp hF).eqSymm
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  unfold eval q
  ipra_enter [hl] with [hp,hF,hq] using [Fermat.subst_prime,subst_count,subst_product,
    subst_weightedVector,subst_mulData]
  ipra_scope l sh Δ shifting [p,F,S,H,P,Q,z]
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans
    (Prf.eqTrans ?_ (weighted_vector_at _ _ _ _ _ _ _ hl).eqSymm)
  unfold weightedCoordinate
  ipra_rw [product_count p' F' S' H' P' Q']
  refine rem_block_sum _ _ _ _ _ _ _ hq ?_
  ipra_enter [hj] with [hp,hF,hl] using [Fermat.subst_prime,subst_count,subst_product,
    subst_weightedVector,subst_mulData]
  ipra_scope j s Γ' shifting [p',F',S',H',P',Q',z',l]
  refine (inner_sum p'' F'' S'' H'' P'' Q'' z'' j l' hp hF hj hl).eqTrans ?_
  refine congrAp2 remF (Prf.eqTrans ?_ (coordinate_mul _ _ _ _ _ _ _ _ _).eqSymm) (.eqRefl _)
  exact congrMul (.eqRefl _) (entry_congr (lift_comm p'' F'' S'' H'' _ _ hp hF) (.eqRefl l'))

#print axioms eval_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
