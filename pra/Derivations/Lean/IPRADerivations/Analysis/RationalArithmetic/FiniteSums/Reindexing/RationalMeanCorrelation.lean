import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalMeanPairing
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalScaledLower

/-! # Mean square as a sum of correlations

For a family of permutations whose average is invariant, pairing
the average with itself is the same as pairing it with the original
vector. Clearing the averaging denominator gives the sum of the
individual correlations. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.Analysis.RationalSignedPairing

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_order natCode_multiply)
open RationalAlgebra (add_congr multiply_associative multiply_commutative multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_refl
  multiply_rationalEq_congr multiply_reciprocal_right positive_nonzero
  multiply_one_left multiply_zero_left)
open RationalFiniteSum (term sum sum_ext termwiseEq subst_term subst_sum sum_well_formed)
open RationalNormalForm (normalize_fixed_point)
open RationalOrthogonalBasis (positive_of_le_pos)
open private positive_natCode_one from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
open private sum_zero_eq_scalarZero from
  IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem dot_comm (a b : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] dot a b N x y ≐ dot b a N y x := by
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hi] using [subst_rationalEq,subst_term,subst_pairT]
  exact rationalEq_of_eq ((dot_at _ _ _ _ _).eqTrans
    ((multiply_commutative _ _).eqTrans (dot_at _ _ _ _ _).eqSymm))

def correlation (p f : PTm 2) : PTm 2 :=
  let N := fstT (var 1)
  let z := fstT (sndT (var 1))
  let y := sndT (sndT (var 1))
  dot f (moved p f) N y (pairT (pairT (var 0) z) y)

def correlations (p f : PTm 2) (N K z y : PTm n) :=
  sum (correlation p f) K (args N z y)

ipra_subst correlations [subst_sum,subst_args]

theorem correlation_at (p f : PTm 2) (N z y j : PTm n) :
    Γ ⊢[PRAAx] term (correlation p f) j (args N z y) ≐
      dot f (moved p f) N y (pairT (pairT j z) y) := by
  change Γ ⊢[PRAAx] Syn.subst ![j,args N z y] (correlation p f) ≐ _
  simp only [correlation,subst_dot,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [args,subst_pairT,subst_dot]

theorem correlations_eq (p f : PTm 2) (N K z y : PTm n) :
    Γ ⊢[PRAAx] correlations p f N K z y ≐ dot f (total p f) N y (args K z y) := by
  ipra_binduct K using [subst_correlations,subst_dot,subst_args]
  · refine (sum_zero_eq_scalarZero _ _).eqTrans ?_
    exact (multiply_zero_left _).eqSymm.eqTrans (dot_zero _ _ _ _ _ _ _).eqSymm
  · ipra_step [ih] using [subst_correlations,subst_dot,subst_args]
    refine (RationalFiniteSum.sum_succ _ _ _).eqTrans ?_
    exact (add_congr ih (correlation_at _ _ _ _ _ _)).eqTrans (dot_succ _ _ _ _ _ _ _ _).eqSymm

variable {p q f : PTm 2} {N K z y B : PTm n}

theorem mean_correlation (hK : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] invariant p q (mean p f) N K (meanData K z y) z) :
    Γ ⊢[PRAAx] multiply (natCode K) (squares (mean p f) N (meanData K z y)) ≐
      correlations p f N K z y := by
  have pos := positive_of_le_pos positive_natCode_one (natCode_order _ _ hK)
  refine (multiply_congr (.eqRefl _) (dot_self _ _ _).eqSymm).eqTrans ?_
  refine (multiply_rationalEq_congr (rationalEq_refl _) (dot_mean f y hK h)).eqTrans ?_
  refine (multiply_congr (.eqRefl _) ((dot_comm _ _ _ _ _).eqTrans (dot_scale _ _ _ _ _ _))).eqTrans ?_
  refine (multiply_associative _ _ _).eqSymm.eqTrans ?_
  refine (multiply_congr (multiply_reciprocal_right _ (positive_nonzero pos))
    (correlations_eq p f N K z y).eqSymm).eqTrans ?_
  exact (multiply_one_left _).eqTrans (normalize_fixed_point _ (sum_well_formed _ _ _))

theorem mean_of_correlations (hK : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] invariant p q (mean p f) N K (meanData K z y) z)
    (cap : Γ ⊢[PRAAx] rationalLE (correlations p f N K z y) (natCode (K*B))) :
    Γ ⊢[PRAAx] rationalLE (squares (mean p f) N (meanData K z y)) (natCode B) :=
  RationalEnergyComparison.cancel_scale hK
    (rationalLE_congr (mean_correlation hK h).eqSymm (natCode_multiply K B).eqSymm cap)

#print axioms correlations_eq
#print axioms mean_correlation
#print axioms mean_of_correlations

end LeanProofs.IPRA.Analysis.RationalSignedPairing
