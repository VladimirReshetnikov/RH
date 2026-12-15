import IPRADerivations.Analysis.Polynomials.Products.RationalConvolutionShift
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.ZeroPadding
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumReversal
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct

/-! # Trimming and reversing the active part of a rational convolution -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.Analysis.RationalEulerProduct

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalDivision (multiply_zero_left multiply_zero_right)
open RationalPolynomialProductGaussianEmbedding (coefficient subst_coefficient contribution_body_at
  contribution_inside contribution_outside product product_lookup subst_product contributionBody)
open RationalPolynomialBuffersGaussianEmbedding (padded_inside padded_outside subst_padded)
open GaussianRationalPolynomialProduct (data subst_data)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open RationalArithmetic (select_zero select_one)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalSumPadding (paddedBody padded_body_at padded_body_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coefficient_clip (P A N k t : PTm n) (h : Γ ⊢[PRAAx] le (succ k) t) :
    Γ ⊢[PRAAx] coefficient P A N t k ≐ coefficient P A N (succ k) k := by
  let f := RationalPolynomialProductGaussianEmbedding.contributionBody
  let x := GaussianRationalPolynomialProduct.data P A N k
  have z : Γ ⊢[PRAAx] RationalFiniteSum.sum (offB f) (monus t (succ k)) (pairT (succ k) x) ≐ scalarZero := by
    apply RationalSumZero.sum_of_zero
    ipra_enter [_hi] using [subst_scalarZero,subst_pairT]
    refine (GaussianRationalFiniteProduct.offset_at _ _ _ _).eqTrans ?_
    unfold x
    simp only [GaussianRationalPolynomialProduct.subst_data]
    exact (contribution_body_at _ _ _ _ _).eqTrans (contribution_outside _ _ _ _ _ (le_add_right _ _))
  exact (RationalSumSegments.sum_congr f (eq_add_of_le h) (.eqRefl x)).eqTrans
    ((RationalSumSegments.split _ _ _ _).eqTrans ((RationalAlgebra.add_congr (.eqRefl _) z).eqTrans
      (RationalSumZero.add_zero_right _ (RationalFiniteSum.sum_well_formed _ _ _))))

#print axioms coefficient_clip

theorem coefficient_window (P A L N k : PTm n) :
    Γ ⊢[PRAAx] coefficient P A N (succ L) k ≐
      RationalFiniteSum.sum (paddedBody contributionBody) (succ k) (pairT (succ L) (data P A N k)) := by
  ipra_cases (lt_or_le L k) as [h,t]
  · exact (padded_body_sum _ _ _ _ (le_trans h (le_succ_self _))).eqSymm
  refine (coefficient_clip _ _ _ _ _ (Common.succ_le_succ t)).eqTrans ?_
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] with [t] using [subst_pairT,subst_data]
  exact ((padded_body_at _ _ _ _).eqTrans (select_one _ _ _ (sg_lt (le_trans hi (Common.succ_le_succ t))))).eqSymm

theorem window_cell (P A L N k i : PTm n) (h : Γ ⊢[PRAAx] le i k) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] inst2 (paddedBody contributionBody) i (pairT (succ L) (data P A N k)) ≐
      multiply (RationalPolynomialBuffersGaussianEmbedding.padded P (succ L) i) (entry A (monus k i)) := by
  refine (padded_body_at _ _ _ _).eqTrans ?_
  ipra_cases (lt_or_le i (succ L)) as [inside,late] with [h,hk]
  · refine (select_one _ _ _ (sg_lt inside)).eqTrans ((contribution_body_at _ _ _ _ _).eqTrans
      ((contribution_inside _ _ _ _ _ h).eqTrans ?_))
    exact multiply_congr (padded_inside _ _ _ inside).eqSymm
      (padded_inside _ _ _ (Common.lt_succ_of_le (le_trans (Common.monus_le_self _ _) hk)))
  exact (select_zero _ _ _ (sg_le late)).eqTrans ((multiply_congr (padded_outside _ _ _ late)
    (.eqRefl _)).eqTrans (multiply_zero_left _)).eqSymm

#print axioms coefficient_window
#print axioms window_cell

theorem coefficient_low_flip (P A L N k : PTm n) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] coefficient P A N (succ L) k ≐ coefficient A P L (succ N) k := by
  let f := paddedBody contributionBody
  let x := pairT (succ L) (data P A N k)
  refine (coefficient_window _ _ _ _ _).eqTrans ((RationalSumReversal.reverse f (succ k) x).eqSymm.eqTrans ?_)
  refine Prf.eqTrans ?_ (coefficient_clip _ _ _ _ _ (Common.succ_le_succ hk)).eqSymm
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  unfold x f
  ipra_enter [hi] with [hk] using [subst_pairT,subst_data,GaussianRationalFiniteSumReversal.subst_data]
  ipra_scope i sh Δ shifting [P,A,L,N,k]
  have low := Common.le_of_lt_succ hi
  refine (GaussianRationalFiniteSumReversal.reverse_body_at _ _ _ _).eqTrans
    ((congrInst2 _ (succ_monus_succ _ _) (.eqRefl _)).eqTrans ?_)
  refine (window_cell _ _ _ _ _ _ (Common.monus_le_self _ _) hk).eqTrans ?_
  refine (multiply_commutative _ _).eqTrans ?_
  exact (multiply_congr (entry_congr (.eqRefl _) (Common.monus_monus_of_le low)) (.eqRefl _)).eqTrans
    ((contribution_body_at _ _ _ _ _).eqTrans (contribution_inside _ _ _ _ _ low)).eqSymm

#print axioms coefficient_low_flip

end LeanProofs.IPRA.Analysis.RationalEulerProduct
