import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstHomogeneous

/-! Degree words are preserved by products whenever the sum of degrees fits the radix. -/

set_option autoImplicit false
set_option maxHeartbeats 1040000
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

theorem homogeneous_initial (p F S H d U : PTm n) :
    Γ ⊢[PRAAx] homogeneous d U (initial p F S H) zero := by
  refine homogeneous_of _ _ _ _ ?_
  ipra_enter [hi] using [subst_initial,subst_exponent,subst_degreeWord,subst_count]
  ipra_scope i sh Δ shifting [p,F,S,H,d,U]
  have c : Δ ⊢[PRAAx] count (initial p' F' S' H') ≐ succ zero := count_make _ _ _
  have z := le_antisymm (Order.le_of_lt_succ (lt_congr (.eqRefl _) c hi)) (zero_le i)
  have e : Δ ⊢[PRAAx] exponent (initial p' F' S' H') zero ≐ zero :=
    (congrFst (initial_term p' F' S' H')).eqTrans (fst_pair _ _)
  ipra_rw [z,e] using [subst_exponent,subst_degreeWord]
  exact MinorSubst.degree_word_zero d' U'

theorem homogeneous_linear (M d U i : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] homogeneous d U (linear M d U i) one := by
  refine homogeneous_of _ _ _ _ ?_
  ipra_enter [ha] with [hd] using [subst_linear,subst_exponent,subst_degreeWord,subst_count]
  ipra_scope a sh Δ shifting [M,d,U,i]
  have h := lt_congr (.eqRefl _) (linear_count M' d' U' i') ha
  ipra_rw [linear_exponent M' d' U' i' a h] using [subst_degreeWord]
  exact MinorSubst.degree_word_power _ _ _ hd h

theorem homogeneous_product (p F S H d U P Q a b : PTm n)
    (h : Γ ⊢[PRAAx] homogeneous d U P a) (g : Γ ⊢[PRAAx] homogeneous d U Q b)
    (room : Γ ⊢[PRAAx] le (a+b) d) :
    Γ ⊢[PRAAx] homogeneous d U (product p F S H P Q) (a+b) := by
  refine homogeneous_of _ _ _ _ ?_
  ipra_enter [hi] with [h,g,room] using [subst_product,subst_homogeneous,subst_count,
    subst_degreeWord,subst_exponent]
  ipra_scope i sh Δ shifting [p,F,S,H,P,Q,d,U,a,b]
  have hit := lt_congr (.eqRefl _) (product_count p' F' S' H' P' Q') hi
  have pos := Common.pos_of_one_le (OrderTactics.one_le_of_mul_left
    (le_trans (Common.one_le_succ _) hit))
  have pair := div_mod_at (x := i) pos
  have sel := Division.quo_lt_of_lt_mul pos hit
  have e := product_exponent p' F' S' H' P' Q' _ _ pair.andE₂ sel
  ipra_rw [pair.andE₁,e,add_comm (exponent Q' (quo i (count P'))) _] using [subst_exponent,subst_degreeWord]
  exact MinorSubst.degree_word_add _ _ _ _ _ _
    (word_at _ _ _ _ _ h pair.andE₂) (word_at _ _ _ _ _ g sel) room

#print axioms homogeneous_initial
#print axioms homogeneous_linear
#print axioms homogeneous_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
