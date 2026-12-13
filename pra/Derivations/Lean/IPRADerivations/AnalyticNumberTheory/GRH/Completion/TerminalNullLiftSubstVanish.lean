import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstRestricted

/-! Every collected coefficient outside the homogeneous degree is the packed zero vector. -/

set_option autoImplicit false
set_option maxHeartbeats 1060000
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
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (labelRange totalDegree)
open TerminalFillingKronecker (substitutedExponent)
open MinorSubst (degreeWord subst_degreeWord)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem partial_off_degree (d U P j l : PTm n)
    (h : Γ ⊢[PRAAx] homogeneous d U P d)
    (miss : Γ ⊢[PRAAx] neg (degreeWord d U j d)) :
    Γ ⊢[PRAAx] partialSum P l (count P) j ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hi] with [h,miss] using [subst_homogeneous,subst_count,subst_degreeWord]
  ipra_scope i sh Δ shifting [d,U,P,j]
  have he := word_at _ _ _ _ _ h hi
  have ne : Δ ⊢[PRAAx] neg (exponent P' i ≐ j') := by
    refine .impI (miss.wk.impE ?_)
    have eq : (exponent P' i ≐ j') :: Δ ⊢[PRAAx] exponent P' i ≐ j' := .hyp0
    ipra_rw [eq.eqSymm] using [subst_degreeWord]
    exact he.wk
  exact (coordinate_body_at _ _ _ _ _).eqTrans
    (mul_eq_zero_of_left ((selector_at _ _ _).eqTrans (eqb_of_ne ne)))

theorem coeff_off_degree (q F d U P j : PTm n)
    (h : Γ ⊢[PRAAx] homogeneous d U P d)
    (miss : Γ ⊢[PRAAx] neg (degreeWord d U j d)) :
    Γ ⊢[PRAAx] coeff q F P j ≐ sequence zero F zero := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [h,miss] using [subst_homogeneous,subst_coeff,subst_degreeWord,subst_sequence]
  refine (coeff_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (sequence_decode zero hl).eqSymm)
  simp only [inst2,PTm.subst_zero]
  exact (congrAp2 remF (partial_off_degree _ _ _ _ _ h miss) (.eqRefl _)).eqTrans (rem_zero _)

theorem expanded_off_degree (p F S H M d U N i j : PTm n)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i N) N ≐ d)
    (miss : Γ ⊢[PRAAx] neg (degreeWord d U j d)) :
    Γ ⊢[PRAAx] coeff (pw p (succ H)) F (expanded p F S H M d U N i) j ≐ sequence zero F zero :=
  coeff_off_degree _ _ _ _ _ _ (homogeneous_expanded p F S H M d U N i degree) miss

#print axioms partial_off_degree
#print axioms coeff_off_degree
#print axioms expanded_off_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
