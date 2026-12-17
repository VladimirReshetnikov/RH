import IPRADerivations.Foundations.RadixMismatch
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingDiagramRows
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingIdentityDelta

/-!
# Identity action on decoded fillings

A retained ordinal determines a bounded word with one digit per column.
Each column digit in turn determines a bounded word of row choices.
Two bounded searches recover a position witnessing any inequality of
ordinals. Thus distinct decoded fillings have a vanishing identity minor
in at least one column, and equal ones have only unit identity minors.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingDiagramRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RadixMismatch (firstDifference subst_firstDifference first_difference)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (selected_increasing)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open TerminalRowMultiplicity (digit_rows_at)
open TerminalRowIncreasing (increasingRows increasing_word_bit_reflection)
open TerminalFillingProductAction (dimension subst_dimension height subst_height
  fillingRadix subst_fillingRadix retainedFillingWord subst_retainedFillingWord
  retainedFillingCount subst_retainedFillingCount retained_filling_word_bound retained_filling_column)
open TerminalFillingIdentityMinor (identity_minor_one identity_minor_zero)
open TerminalWeylCoefficientSplit (identityFillingBody identityFilling
  identityMinor identity_filling_body_at splitting splitting_at)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalProductAlgebra (product_one_of_terms product_zero_at)
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticDivision (qone)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem decoded_increasing (D d i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] increasingRows (entry (decodedFilling D d i) k) (height (entry D k)) := by
  ipra_rw [decoded_filling_at D d i k hk]
  exact (increasing_word_bit_reflection _ _ _).andE₁.impE
    (retained_filling_column D d i k hi hk).andE₂

private theorem retained_word_ne {D d i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d)) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] neg (retainedFillingWord D d i ≐ retainedFillingWord D d j) := by
  unfold retainedFillingWord
  refine .orE (Order.lt_or_gt_of_ne hne) ?_ ?_
  · exact Common.ne_of_lt (selected_increasing _ _ _ _ _ Prf.hyp0 hj.wk)
  · exact Order.ne_symm (Common.ne_of_lt (selected_increasing _ _ _ _ _ Prf.hyp0 hi.wk))

def differingColumn (D d i j : PTm n) : PTm n :=
  firstDifference (fillingRadix D d) d (retainedFillingWord D d i) (retainedFillingWord D d j)

ipra_subst differingColumn [subst_firstDifference,subst_fillingRadix,subst_retainedFillingWord]

def differingPosition (D d i j : PTm n) : PTm n :=
  let k := differingColumn D d i j
  let b := fillingRadix D d
  firstDifference (dimension (entry D k)) (height (entry D k))
    (digit b (retainedFillingWord D d i) k) (digit b (retainedFillingWord D d j) k)

ipra_subst differingPosition [subst_firstDifference,subst_dimension,subst_height,subst_entry,
  subst_differingColumn,subst_digit,subst_fillingRadix,subst_retainedFillingWord]

theorem decoded_entry (D d i k l : PTm n) (hk : Γ ⊢[PRAAx] lt k d)
    (hl : Γ ⊢[PRAAx] lt l (height (entry D k))) :
    Γ ⊢[PRAAx] entry (entry (decodedFilling D d i) k) l ≐
      digit (dimension (entry D k)) (digit (fillingRadix D d) (retainedFillingWord D d i) k) l :=
  (entry_congr (decoded_filling_at D d i k hk) (.eqRefl _)).eqTrans (digit_rows_at _ _ hl)

/-- A bounded column and a bounded position in it distinguish two distinct retained ordinals. -/
theorem decoded_mismatch (D d i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d)) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    let k := differingColumn D d i j
    let l := differingPosition D d i j
    Γ ⊢[PRAAx] lt k d ⋏ (lt l (height (entry D k)) ⋏
      neg (entry (entry (decodedFilling D d i) k) l ≐ entry (entry (decodedFilling D d j) k) l)) := by
  intro k l
  have cols := first_difference (retained_filling_word_bound D d i hi)
    (retained_filling_word_bound D d j hj) (retained_word_ne hi hj hne)
  have rows := first_difference (retained_filling_column D d i k hi cols.andE₁).andE₁
    (retained_filling_column D d j k hj cols.andE₁).andE₁ cols.andE₂
  have left := decoded_entry D d i k l cols.andE₁ rows.andE₁
  have right := decoded_entry D d j k l cols.andE₁ rows.andE₁
  exact .andI cols.andE₁ (.andI rows.andE₁ (.impI
    (rows.andE₂.wk.impE (left.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans right.wk)))))

private theorem factor_at (D d i j k : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] inst2 identityFillingBody k
      (pairT (decodedFilling D d i) (pairT (decodedFilling D d j) (diagramHeights D d))) ≐
      identityMinor (entry (decodedFilling D d i) k) (entry (decodedFilling D d j) k)
        (height (entry D k)) := by
  refine (identity_filling_body_at _ _ _ _).eqTrans ?_
  ipra_rw [height_at D d k hk]

private theorem diagonal (D d i : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] identityFilling (decodedFilling D d i) (decodedFilling D d i)
      (diagramHeights D d) d ≐ qone := by
  refine product_one_of_terms _ _ _ ?_
  ipra_enter [hk] with [hi] using
    [subst_retainedFillingCount,subst_decodedFilling,subst_diagramHeights,subst_pairT]
  refine (factor_at _ _ _ _ _ hk).eqTrans (identity_minor_one _ _ _ (decoded_increasing _ _ _ _ hi hk) ?_)
  exact .allI (.impI (.eqRefl _))

private theorem off_diagonal (D d i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d)) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] identityFilling (decodedFilling D d i) (decodedFilling D d j)
      (diagramHeights D d) d ≐ qzero := by
  have diff := decoded_mismatch D d i j hi hj hne
  have hk := diff.andE₁
  refine product_zero_at _ _ _ _ hk ((factor_at _ _ _ _ _ hk).eqTrans ?_)
  exact identity_minor_zero _ _ _ _ (decoded_increasing _ _ _ _ hi hk)
    (decoded_increasing _ _ _ _ hj hk) diff.andE₂.andE₁ diff.andE₂.andE₂

/-- The full identity-minor product is the Kronecker delta on retained ordinals. -/
theorem decoded_identity_delta (D d i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] identityFilling (decodedFilling D d i) (decodedFilling D d j)
      (diagramHeights D d) d ≐ delta i j := by
  refine .orE (eq_or_ne i j) ?_ ?_
  · ipra_branch e with [hi]
    refine Prf.eqTrans ?_ (delta_equal _ _ e).eqSymm
    ipra_rw [← e]
    exact diagonal D d i hi
  · exact (off_diagonal D d i j hi.wk hj.wk Prf.hyp0).eqTrans (delta_unequal _ _ Prf.hyp0).eqSymm

/-- With both lists given by the increasing fillings, the splitting matrix is the identity. -/
theorem increasing_splitting_at (D d i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d)) :
    let L := increasingFillings D d
    let N := retainedFillingCount D d
    Γ ⊢[PRAAx] cell (splitting L L (diagramHeights D d) d N N) i j ≐ delta i j := by
  refine (splitting_at _ _ _ _ _ _ _ _ hi hj).eqTrans ?_
  ipra_rw [increasing_filling_at D d i hi, increasing_filling_at D d j hj]
  exact decoded_identity_delta D d i j hi hj

#print axioms decoded_mismatch
#print axioms decoded_identity_delta
#print axioms increasing_splitting_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingDiagramRows
