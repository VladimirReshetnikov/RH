import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalPairedSquares

/-! # Unweighted Cauchy–Schwarz for signed rational finite sums -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.Analysis.RationalSignedPairing

open_ipra
open RationalFiniteSum (term sum termwiseEq sum_ext)
open RationalArgmin (rationalEq rationalLE subst_rationalEq rationalLE_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (positive divide subst_divide positive_nonzero multiply_divide_cancel
  multiply_one_left multiply_one_right rationalEq_recode rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalPositiveDefiniteInverse (rational_weighted_cauchy_schwarz weightedSqBody weightedDivSqBody
  dotProdBody)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarOne)
open GaussianRationalSyntheticBounds (natCode)
open private positive_natCode_one from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem divide_one (a : PTm n) : Γ ⊢[PRAAx] rationalEq (divide a scalarOne) a := by
  have nz := positive_nonzero (positive_natCode_one (Γ := Γ) (n := n))
  have e := (multiply_one_right (Γ := Γ) (divide a scalarOne)).eqSymm.eqTrans
    (multiply_divide_cancel a scalarOne nz)
  exact rationalEq_trans (rationalEq_symm (rationalEq_recode _))
    (rationalEq_trans (rationalEq_of_eq e) (rationalEq_recode _))

theorem weighted_sq (a : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] sum (weightedSqBody scalarOne a) N x ≐ sum (multiply a a) N x := by
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hi] using [subst_rationalEq,RationalFiniteSum.subst_term]
  unfold term inst2 weightedSqBody
  simp only [subst_multiply,subst_scalarOne]
  exact rationalEq_trans (rationalEq_of_eq (multiply_one_left _)) (rationalEq_recode _)

theorem weighted_div (a : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] sum (weightedDivSqBody scalarOne a) N x ≐ sum (multiply a a) N x := by
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hi] using [subst_rationalEq,RationalFiniteSum.subst_term]
  unfold term inst2 weightedDivSqBody
  simp only [subst_divide,subst_multiply,subst_scalarOne]
  exact divide_one _

theorem cauchy (a b : PTm 2) (N x : PTm n) :
    let A := sum (multiply a a) N x
    let B := sum (multiply b b) N x
    let X := sum (multiply a b) N x
    Γ ⊢[PRAAx] rationalLE scalarZero A ⋏ rationalLE scalarZero B ⋏
      rationalLE (multiply X X) (multiply A B) := by
  intro A B X
  have h := rational_weighted_cauchy_schwarz (Γ := Γ) a b scalarOne N x (by
    ipra_enter [hi] using [RationalDivision.subst_positive,subst_inst2]
    unfold inst2
    rw [subst_scalarOne]
    exact positive_natCode_one)
  have u := weighted_sq (Γ := Γ) a N x
  have v := weighted_div (Γ := Γ) b N x
  exact .andI (rationalLE_congr (.eqRefl _) u h.andE₁) (.andI
    (rationalLE_congr (.eqRefl _) v h.andE₂.andE₁)
    (rationalLE_congr (.eqRefl _) (RationalAlgebra.multiply_congr u v) h.andE₂.andE₂))

#print axioms cauchy

end LeanProofs.IPRA.Analysis.RationalSignedPairing
