import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualTermBlock

/-! A linear factor gives a sum over the occupied digits of the requested monomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open MinorSubst (degreeWord subst_degreeWord)
open LiftSubst

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_product_linear (p F S H P M d U i b k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] homogeneous d U P k) (w : Γ ⊢[PRAAx] degreeWord d U b (succ k))
    (room : Γ ⊢[PRAAx] le (succ k) d) :
    Γ ⊢[PRAAx] coeff (pw p (succ H)) F (product p F S H P (linear M d U i)) b ≐
      weightedVector termWeight termVector (pw p (succ H)) F U (termData p F S H P M d U i b) := by
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  unfold coeff
  ipra_enter [hl] with [hp,hF,hq,h,w,room] using [Fermat.subst_prime,subst_homogeneous,
    subst_degreeWord,subst_count,subst_product,subst_linear,subst_weightedVector,subst_termData]
  ipra_scope l sh Δ shifting [p,F,S,H,P,M,d,U,i]
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans
    (Prf.eqTrans ?_ (weighted_vector_at _ _ _ _ _ _ _ hl).eqSymm)
  unfold weightedCoordinate
  ipra_rw [product_count p' F' S' H' P' (linear M' d' U' i'),linear_count M' d' U' i']
  refine rem_block_sum _ _ _ _ _ _ _ hq ?_
  ipra_enter [hj] with [hp,hF,hl,h,w,room] using [Fermat.subst_prime,subst_homogeneous,
    subst_degreeWord,subst_count,subst_product,subst_linear,subst_termData]
  exact selector_block _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF h w room hj hl

#print axioms coeff_product_linear

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
