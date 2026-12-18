import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # A common row sum must vanish if all column sums vanish -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFiniteFubini

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open RationalNormalForm (wellFormed normalize_well_formed normalize_fixed_point)
open RationalGaussianEmbedding (scalarZero)
open RationalSumConstants (constantBody sum_constant)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalDivision (multiply_zero_left multiply_one_right multiply_reciprocal_right)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open RationalFiniteSum (sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 3} {c N M x : PTm n}

theorem cancel_positive_count (hn : Γ ⊢[PRAAx] le one N) (hc : Γ ⊢[PRAAx] wellFormed c)
    (e : Γ ⊢[PRAAx] multiply c (fraction N one) ≐ scalarZero) :
    Γ ⊢[PRAAx] c ≐ scalarZero := by
  have h := (RationalPrimeValuation.value_of_representation two (fraction N one) one (ZT.ofNat N)
    prime_two (le_congr (.eqRefl _) (zabs_ofNat N).eqSymm hn) (le_refl one)
    (fraction_represents _ _ (le_refl one))).andE₁
  refine (normalize_fixed_point c hc).eqSymm.eqTrans ((multiply_one_right _).eqSymm.eqTrans ?_)
  exact (multiply_congr (.eqRefl _) (multiply_reciprocal_right _ h).eqSymm).eqTrans
    ((multiply_associative _ _ _).eqSymm.eqTrans ((multiply_congr e (.eqRefl _)).eqTrans
      (multiply_zero_left _)))

theorem constant_rows_zero (hn : Γ ⊢[PRAAx] le one N) (hc : Γ ⊢[PRAAx] wellFormed c)
    (r : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      row A (var 0) (Syn.shift M) (Syn.shift x) ≐ Syn.shift c))
    (s : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      column A (var 0) (Syn.shift N) (Syn.shift x) ≐ scalarZero)) :
    Γ ⊢[PRAAx] c ≐ scalarZero := by
  refine cancel_positive_count hn hc ((sum_constant N c hc).eqSymm.eqTrans ?_)
  refine (RationalKernel.sum_eq _ _ _ _ _ ?_).eqTrans ((fubini A N M x).eqTrans ?_)
  · ipra_enter [hi] using [subst_pairT]
    exact ((row_sum_at _ _ _ _).eqTrans (r.allOpen.wk.impE hi)).eqSymm
  refine (RationalKernel.sum_eq _ constantBody M _ scalarZero ?_).eqTrans ?_
  · ipra_enter [hj] using [subst_pairT]
    exact (column_sum_at _ _ _ _).eqTrans (s.allOpen.wk.impE hj)
  exact (sum_constant M scalarZero (normalize_well_formed _ _ (le_refl one))).eqTrans (multiply_zero_left _)

#print axioms cancel_positive_count
#print axioms constant_rows_zero

end LeanProofs.IPRA.Analysis.RationalFiniteFubini
