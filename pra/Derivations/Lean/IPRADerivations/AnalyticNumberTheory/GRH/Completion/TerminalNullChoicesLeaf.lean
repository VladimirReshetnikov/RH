import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesCell

/-! Each nonzero cell of the actual normal series is the original
exponential scalar times a p-integral factor and one selected
coefficient for each of its slots. The same slots, with their
power indices, fit into the degree left by the prefactor. -/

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

def xiCell (p D I W N A J B m R k r i t : PTm n) :=
  seriesCell p D I (xiChoices p N J m) (xiRowsData p N A J B m) W N R k r i t
ipra_subst xiCell

theorem xi_cell_split (p D I W N A J B m R k r i t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] xiIntegralInputs p N A B m)
    (hw : Γ ⊢[PRAAx] coefficients p W (succ N)) (hk : Γ ⊢[PRAAx] lt k R)
    (h : Γ ⊢[PRAAx] neg (xiCell p D I W N A J B m R k r i t ≐ scalarZero)) :
    let M := xiChoices p N J m
    let w := mixWidth M R i
    let d := quo t w
    let b := rem t w
    let u := picksWord M i b
    let v := routeWord M R i (monus k d) b
    let x := xiWalk p N A J B m R v
    let c := multiply (entry W d) (pickProduct multiplierRows M i u x)
    Γ ⊢[PRAAx] residue p D I i ≐ r ⋏ le d k ⋏ integral p c ⋏
      xiCell p D I W N A J B m R k r i t ≐
        multiply (TerminalJetExponential.scalar p D I i) (multiply c (pickProduct lastRows M i u x)) := by
  intro M w d b u v x c
  have cell := series_cell_live _ _ _ _ _ _ _ _ _ _ _ _ h
  have q := mixed_live p N A J B m W R i k d b cell.andE₂.andE₂.andE₂.andE₂
  have step := xi_outer_split _ _ _ _ _ _ _ _ _ _ hp ha cell.andE₂.andE₁
    (lt_of_le_of_lt (Common.monus_le_self k d) hk) q.andE₂.andE₂
  refine .andI cell.andE₂.andE₂.andE₁ (.andI q.andE₁
    (.andI (integral_multiply _ _ _ hp (TerminalJetExponential.read _ _ _ _ hw cell.andE₁) step.andE₁) ?_))
  refine cell.andE₂.andE₂.andE₂.andE₁.eqTrans (multiply_congr (.eqRefl _) (q.andE₂.andE₁.eqTrans ?_))
  exact (multiply_congr (.eqRefl _) step.andE₂).eqTrans (multiply_associative _ _ _).eqSymm

theorem xi_cell_total (p D I W N A E J B m R k r i t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] couplingInputs p N A E m)
    (hk : Γ ⊢[PRAAx] lt k R)
    (h : Γ ⊢[PRAAx] neg (xiCell p D I W N A J B m R k r i t ≐ scalarZero)) :
    let M := xiChoices p N J m
    let L := repeatedCount p J m
    let w := mixWidth M R i
    let d := quo t w
    let u := picksWord M i (rem t w)
    Γ ⊢[PRAAx] le (d + couplingTotal p (chosenTable N L M E u i) (chosenTable N L M J u i) i) k := by
  intro M L w d u
  have cell := series_cell_live _ _ _ _ _ _ _ _ _ _ _ _ h
  have q := mixed_live p N A J B m W R i k d (rem t w) cell.andE₂.andE₂.andE₂.andE₂
  have low := xi_outer_total _ _ _ _ _ _ _ _ _ _ _ hp ha cell.andE₂.andE₁
    (lt_of_le_of_lt (Common.monus_le_self k d) hk) q.andE₂.andE₂
  exact le_congr (.eqRefl _) (eq_add_of_le q.andE₁).eqSymm (add_le_add_left _ low)

#print axioms xi_cell_split
#print axioms xi_cell_total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
