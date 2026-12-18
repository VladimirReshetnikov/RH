import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReferenceHeight
import IPRADerivations.Foundations.FiniteHausdorff
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalL1Algebra

/-! An entrywise bound also controls the computed height. Each row uses the ceiling of its largest L1 norm, with one unit reserved above the row maxima. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.FiniteHausdorff (maximum_bound)
open GaussianCharacteristicFactorBounds (entryBounds rowBounds)
open GaussianCoefficientNameBounds (M subst_M ceilM max_zero max_succ max_natural_representation)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalL1Algebra (qL1_of_bounded)
open GaussianRationalMetric (comparison_to_cleared)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents natCode_order)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE transitive eq_le left denominator_positive)
open RationalArithmetic (maximum maximum_left maximum_right recode_equal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem max_le {a b c : PTm n} (ha : Γ ⊢[PRAAx] rationalLE a c)
    (hb : Γ ⊢[PRAAx] rationalLE b c) : Γ ⊢[PRAAx] rationalLE (maximum a b) c := by
  ipra_cases (lt_or_le (left b a) (left a b)) as [h,g] with [ha,hb]
  · exact rationalLE_congr (maximum_left a b h).eqSymm (.eqRefl _) (transitive (eq_le (recode_equal a)) ha)
  · exact rationalLE_congr (maximum_right a b g).eqSymm (.eqRefl _) (transitive (eq_le (recode_equal b)) hb)

theorem row_max (A m B i : PTm n) (h : Γ ⊢[PRAAx] rowBounds A m B i) :
    Γ ⊢[PRAAx] rationalLE (M reader m (entry A i)) (natCode (two*B)) := by
  ipra_induct_upto m (le_QF _ _) using [subst_rationalLE,subst_M,subst_entry,subst_natCode]
  · exact rationalLE_congr (max_zero reader _).eqSymm (.eqRefl _) (natCode_order _ _ (zero_le _))
  · ipra_step [ih,hj]
    ipra_scope j sh Δ shifting [A,i,B]
    have r : Δ ⊢[PRAAx] ap3 reader j zero (entry A' i') ≐ cell A' i' j := by
      simpa [reader,ap3,cell] using toPR_eq (Γ := Δ) (entry (var 2) (var 0) : PTm 3) ![j,zero,entry A' i']
    have v := bound_congr r.eqSymm (.eqRefl _) (.eqRefl _) (h.allOpen.wk.wk.impE hj)
    exact rationalLE_congr (max_succ reader _ _).eqSymm (.eqRefl _)
      (max_le ih (qL1_of_bounded _ _ _ (le_refl one) v))

theorem row_ceiling (A m B i : PTm n) (h : Γ ⊢[PRAAx] rowBounds A m B i) :
    Γ ⊢[PRAAx] le (ceilM reader m (entry A i)) (two*B) := by
  have l := comparison_to_cleared _ _ _ _ _ _ (max_natural_representation reader m (entry A i))
    (natCode_represents _) (row_max A m B i h)
  exact GaussianDescentClockArithmetic.ceiling_least _ _ _ (denominator_positive _)
    (le_congr (one_mul _) (mul_comm _ _) l)

theorem cap_le (A m B : PTm n) (h : Γ ⊢[PRAAx] entryBounds A m B) :
    Γ ⊢[PRAAx] le (cap A m m) (succ (two*B)) := by
  refine Common.succ_le_succ (maximum_bound rowBody m (pairT m A) (two*B) ?_)
  ipra_enter [hi] using [subst_inst2]
  ipra_scope i sh Δ shifting [A,m,B]
  have e : Δ ⊢[PRAAx] inst2 rowBody i (pairT m' A') ≐ ceilM reader m' (entry A' i) := by
    ipra_eval [rowBody]
  exact le_congr e.eqSymm (.eqRefl _) (row_ceiling A' m' B' i (h.allOpen.wk.impE hi))

#print axioms row_max
#print axioms row_ceiling
#print axioms cap_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

namespace LeanProofs.IPRA.Analysis.GaussianReferenceGram

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
  (row_max row_ceiling cap_le)

end LeanProofs.IPRA.Analysis.GaussianReferenceGram
