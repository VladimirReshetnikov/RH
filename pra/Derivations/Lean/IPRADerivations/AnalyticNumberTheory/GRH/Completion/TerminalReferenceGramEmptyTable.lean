import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramCell
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotSeed

/-! An empty product of filling spaces has exactly one retained row.
The row's constant coefficient survives at every common horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedReflection (all_fail sgB)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank_zero rank_succ)
open GaussianRationalTupleExpansion (tupleData)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalSyntheticDivision (qone)
open TerminalFillingProductAction (retainedFillingCount fillingRadix)
open TerminalFillingPolynomialRows (coefficientTable coefficient_table_at)
open SourceCoefficientReductionPivotSeed (zeroHeights zero_height_coefficient)
open private wordMask word_mask_at retainedChoice from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingProductAction

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem empty_rows (F : PTm n) :
    Γ ⊢[PRAAx] retainedFillingCount F zero ≐ one := by
  let m := fillingRadix F zero
  let x := tupleData m zero F
  have h : Γ ⊢[PRAAx] neg (inst2 wordMask zero x ≐ zero) := by
    refine .impI ?_
    have off := (word_mask_at (Γ := (inst2 wordMask zero x ≐ zero) :: Γ)
      F zero m zero).eqSymm.eqTrans Prf.hyp0
    unfold retainedChoice at off
    exact lt_zero_absurd _ (all_fail _ off).andE₁
  refine (congrAp2 (sumF (sgB wordMask)) (pw_zero m) (.eqRefl x)).eqTrans ?_
  exact (rank_succ wordMask zero x).eqTrans
    ((congrAdd (rank_zero wordMask x) (sg_of_ne h)).eqTrans (zero_add _))

theorem empty_coefficient (F b R H : PTm n) (h : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] cell (coefficientTable F b zero R H) zero zero ≐ qone := by
  refine (coefficient_table_at F b zero R H zero zero h (zero_le H)).eqTrans ?_
  refine zero_height_coefficient _ b zero ?_
  unfold zeroHeights
  ipra_enter [hj]
  exact lt_zero_absurd _ hj

#print axioms empty_rows
#print axioms empty_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
