import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaGridStep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaGridAtom

/-! Identify every term of the ordered grid with its source occurrence list, including overflow. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr)
open TerminalRowMultiplicity (digitRows subst_digitRows digit_rows_at)
open TerminalFillingKronecker (labelRange subst_labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prefix_list_zero (p d Q b m E T Λ q F R S L A J : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] prefixList p d Q b m E T Λ q F R S L A J zero ≐
      jetUnit q F R S (wordLength d (volume Q b m)) := by
  dsimp only [prefixList,LiftSubst.blocks,couplingTotal]
  ipra_rw [block_expansion_zero,lambda_zero,sum_zero] using [subst_degreeList]
  exact degree_list_unit _ _ _ _ _ _ _ hq hF hR

theorem xi_product_prefix (p d Q b m E T B Λ q F R S r L J A i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] routes T B Q r)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (ha : Γ ⊢[PRAAx] lt A (pw r L)) (bound : Γ ⊢[PRAAx] le i L) :
    Γ ⊢[PRAAx] xiProduct p d Q b m E T Λ q F R S r i J A ≐
      prefixList p d Q b m E T Λ q F R S L (digitRows r L A) (digitRows d L J) i := by
  ipra_induct_upto i using [subst_xiProduct,subst_prefixList,subst_digitRows]
  · refine (jet_product_zero _ _ _ _ _ _ _).eqTrans ?_
    exact (prefix_list_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR).eqSymm
  · ipra_step [ih,hi] with [hp,perm,hq,hF,ha,bound] using [subst_xiProduct,subst_prefixList,
      subst_digitRows,subst_prime,subst_routes,pw]
    have live := lt_of_lt_of_le hi bound
    have pos := le_trans Common.one_le_two hq
    refine (jet_product_succ _ _ _ _ _ _ _ _).eqTrans ?_
    refine Prf.eqTrans ?_ (prefix_list_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pos hF live).eqSymm
    exact jet_mul_congr _ _ _ _ _ ih (xi_digit_factor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp perm pos ha live)

theorem xi_product_list (p d Q b m E T B Λ q F R S r L J A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] routes T B Q r)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (ha : Γ ⊢[PRAAx] lt A (pw r L)) :
    let u := digitRows r L A
    let v := digitRows d L J
    let P := couplingWords p d Q b m E T u v L
    let V := lambdaProduct q F R S Λ u v L
    let h := couplingTotal p (chosenExponents E u L) v L
    Γ ⊢[PRAAx] xiProduct p d Q b m E T Λ q F R S r L J A ≐ degreeList d (volume Q b m) q F P V h :=
  xi_product_prefix p d Q b m E T B Λ q F R S r L J A L hp perm hq hF hR ha (le_refl L)

#print axioms prefix_list_zero
#print axioms xi_product_prefix
#print axioms xi_product_list

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
