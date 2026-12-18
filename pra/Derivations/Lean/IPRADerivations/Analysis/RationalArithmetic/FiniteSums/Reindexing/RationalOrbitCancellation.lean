import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalMeanCorrelation
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtZero

/-! # A scalar correlation criterion for cancellation on every orbit

For an invariant orbit sum, its squared norm is the number of moves
times the sum of correlations with individual moves. Thus one scalar
identity forces all orbit sums to vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.RationalSignedPairing

open_ipra
open RationalArgmin (rationalEq rationalLE subst_rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (multiply multiply_guard subst_multiply)
open RationalDivision (rationalEq_refl multiply_rationalEq_congr multiply_zero_right)
open RationalFiniteSum (sum sum_succ sum_well_formed term)
open RationalGaussianEmbedding (scalarZero)
open RationalPositiveDefiniteInverse (sq_nonneg)
open GaussianRationalSyntheticBounds (natCode add_monotone)
open GaussianRationalLinearProduct (scalar_add_zero scalar_zero_add)
open private square_zero from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtZero

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q f : PTm 2} {i N K z y : PTm n}

theorem square_le_squares (f : PTm 2) (y : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalLE (multiply (inst2 f i y) (inst2 f i y)) (squares f N y) := by
  have step (k : PTm n) : Γ ⊢[PRAAx] lt i k ⟶
      rationalLE (multiply (inst2 f i y) (inst2 f i y)) (squares f k y) := by
    ipra_binduct k using [subst_rationalLE,subst_multiply,subst_inst2,subst_squares]
    · exact .impI (lt_zero_absurd _ Prf.hyp0)
    ipra_step [ih] using [subst_rationalLE,subst_multiply,subst_inst2,subst_squares]
    ipra_enter [h] with [ih]
    unfold squares
    refine rationalLE_congr (.eqRefl _) (RationalFiniteSum.sum_succ _ _ _).eqSymm ?_
    unfold term inst2
    rw [subst_multiply]
    ipra_cases (Order.lt_succ_cases h) as [low,eq] with [ih]
    · have e := ih.impE low
      exact rationalLE_congr (scalar_add_zero _ (multiply_guard _ _)) (.eqRefl _)
        (add_monotone _ _ _ _ e (sq_nonneg _))
    have e := congrInst2 f eq.eqSymm (.eqRefl (Syn.shift y))
    refine rationalLE_congr (RationalAlgebra.multiply_congr e e) (.eqRefl _) ?_
    exact rationalLE_congr (scalar_zero_add _ (multiply_guard _ _)) (.eqRefl _)
      (add_monotone _ _ _ _ (cauchy f f _ _).andE₁ (reflexive _))
  exact (step N).impE hi

theorem orbit_squares (h : Γ ⊢[PRAAx] invariant p q (total p f) N K (args K z y) z) :
    Γ ⊢[PRAAx] squares (total p f) N (args K z y) ≐ multiply (natCode K) (correlations p f N K z y) :=
  (dot_self _ _ _).eqSymm.eqTrans (((dot_total f y h K).impE (le_refl K)).eqTrans
    (RationalAlgebra.multiply_congr (.eqRefl _)
      ((dot_comm _ _ _ _ _).eqTrans (correlations_eq _ _ _ _ _ _).eqSymm)))

theorem orbit_zero_of_correlations (h : Γ ⊢[PRAAx] invariant p q (total p f) N K (args K z y) z)
    (a : Γ ⊢[PRAAx] rationalEq (correlations p f N K z y) scalarZero)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalEq (inst2 (total p f) i (args K z y)) scalarZero := by
  have e := (orbit_squares h).eqTrans ((multiply_rationalEq_congr (rationalEq_refl _) a).eqTrans
    (multiply_zero_right _))
  exact square_zero (rationalLE_congr (.eqRefl _) e (square_le_squares _ _ hi))

#print axioms square_le_squares
#print axioms orbit_squares
#print axioms orbit_zero_of_correlations

end LeanProofs.IPRA.Analysis.RationalSignedPairing
