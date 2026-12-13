import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesLeaf

/-! Read any slot of a live summand using its linear index. The two
exponents satisfy the joint digit bound at the original output degree.
The coefficient selected in the product is the corresponding entry
of the original coupling table. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append subst_append digit_new digit_before)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalFiniteSum (subst_sum sum_well_formed)
open TerminalJetChain (sum_of_zero)
open GaussianRationalTupleExpansion (choiceBody choiceData choice_body_at subst_choiceData tupleData subst_tupleData)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
open GaussianRationalFubini (row_body_at row_entry)
open RationalFiniteFubini (rowFirst row_sum_at)
open GaussianRationalFiniteProduct (offset_at)
open RationalSumSegments (sum_congr)
open RationalGaussianRealPart (rational_sum_zero)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_unique)

open RationalPolynomialPowers (power subst_power)
open RationalPolynomialProductGaussianEmbedding
  (coefficient contribution contribution_inside contribution_outside subst_contribution
    contribution_body_at)
open GaussianRationalPolynomialProduct (subst_data)
open RationalSumLinearity (scaled_term sum_homogeneous scaledBody scaledSum)
open TerminalJetExponential (residue subst_residue subst_scalar summand series)
open Primes (prime)
open TerminalJetExponential (coefficients subst_coefficients)
open RationalDeterminantPrimeIntegral (integral integral_multiply subst_integral)
open private integral_one integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem xi_cell_slot (p D I W N A E J B m R k r i t j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] xiIntegralInputs p N A B m)
    (he : Γ ⊢[PRAAx] couplingInputs p N A E m) (hk : Γ ⊢[PRAAx] lt k R)
    (h : Γ ⊢[PRAAx] neg (xiCell p D I W N A J B m R k r i t ≐ scalarZero))
    (hj : Γ ⊢[PRAAx] lt j i) :
    let M := xiChoices p N J m
    let L := repeatedCount p J m
    let w := mixWidth M R i
    let d := quo t w
    let b := rem t w
    let u := picksWord M i b
    let v := routeWord M R i (monus k d) b
    let x := xiWalk p N A J B m R v
    let y := digit M u j
    let a := chosenSlot N L y
    let z := chosenDegree p N J L y (jumpSize R v j)
    Γ ⊢[PRAAx] lt a m ⋏ lt z (succ N) ⋏ lt (entry E a + entry J a) (slotDigits p k) ⋏
      inst3 lastRows j y x ≐ entry (entry A a) z := by
  intro M L w d b u v x y a z
  have cell := series_cell_live _ _ _ _ _ _ _ _ _ _ _ _ h
  have q := mixed_live p N A J B m W R i k d b cell.andE₂.andE₂.andE₂.andE₂
  have outer := (xi_outer_live _ _ _ _ _ _ _ _ _ _ q.andE₂.andE₂).andE₂.andE₂
  have hd := lt_of_le_of_lt (Common.monus_le_self k d) hk
  have hu := (decode_words M R i (monus k d) b cell.andE₂.andE₁ hd).andE₂
  have last := xi_pick_last p N A J B m R v i u j hp ha hu outer hj
  refine .andI last.andE₁ (.andI last.andE₂.andE₁ (.andI ?_ (last_row p N A J B m R v j y)))
  have total := xi_cell_total _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp he hk h
  have bound := coupling_pair_lt p k (chosenTable N L M E u i) (chosenTable N L M J u i) i j hp
    (le_trans (le_add_left _ d) total) hj
  exact lt_congr (congrAdd (chosen_table_at _ _ _ _ _ _ _ hj) (chosen_table_at _ _ _ _ _ _ _ hj))
    (.eqRefl _) bound

theorem xi_series_entry (p D I W N A J B m R k r H s : PTm n) :
    let M := xiChoices p N J m
    let T := seriesWidth N M R H
    let x := xiRowsData p N A J B m
    Γ ⊢[PRAAx] inst2 (rectangleBody seriesMatrix) s (pairT T (seriesData p D I M x W N R k r)) ≐
      xiCell p D I W N A J B m R k r (quo s T) (rem s T) := by
  intro M T x
  exact (rectangle_body_at _ _ _ _).eqTrans (series_cell_at _ _ _ _ _ _ _ _ _ _ _ _)

#print axioms xi_cell_slot
#print axioms xi_series_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
