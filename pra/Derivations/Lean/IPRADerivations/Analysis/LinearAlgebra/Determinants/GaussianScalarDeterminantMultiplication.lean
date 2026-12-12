import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantExpansion
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarColumnSelection
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums

/-!
# Multiplicativity of the actual scalar determinant

After expanding the determinant of the matrix product over all choice words,
each inner sum is a determinant of selected columns of the left matrix
times the corresponding word product of the right matrix. Sorting proves
that a repeated digit gives zero and that a permutation contributes its
sign times the original determinant. The existing filter then recovers the
determinant of the right matrix.

Both inputs may be arbitrary scalar table codes. Every size, word and index
in this proof is numerical, and the closed theorem has no premises.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianScalarDeterminantMultiplication

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (signPoint subst_signPoint)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant
  (scalarDet scalarSum signedBody signedTerm signed_body_at scalar_leibniz rawProduct
    subst_rawProduct subst_factorData factor_body_at)
open LeanProofs.IPRA.Analysis.GaussianScalarColumnSelection (columns subst_columns columns_lookup selectedDet)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantExpansion
  (leftEntry rightEntry signedChoiceEntry left_entry_at right_entry_at signed_choice_at choice_product_split)
open LeanProofs.IPRA.Analysis.GaussianRationalTupleExpansion
  (choiceProduct subst_choiceData choice_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalarData subst_scalarData matrixProduct)
open LeanProofs.IPRA.Analysis.GaussianReciprocalHorner (qmul_associative)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra (qmul_commutative)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (termsEqual multiplyBody multiply_body_at sum_multiply)
open LeanProofs.IPRA.Analysis.GaussianRationalFubini (column columnBody column_entry)

local notation "wordLimit" => Foundations.RuntimePermutationWords.horizon
local notation "retainedCount" => Foundations.RuntimePermutationWords.count
local notation "wordFilter" => Foundations.RuntimePermutationWords.keepBody
local notation "wordBit" => Foundations.RuntimePermutationWords.permutationBit

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The left factors read the selected columns of the original left matrix. -/
theorem left_choice (A B m w u : PTm n) : Γ ⊢[PRAAx]
    choiceProduct leftEntry m m u (scalarData A B m w) ≐ rawProduct (columns A m u) m w := by
  apply GaussianRationalFiniteProduct.product_congr_bounded
  ipra_enter [hj]
  let s : PTm n → PTm (n + 1) := Syn.shift; let j : PTm (n + 1) := var 0; let Δ := lt j (s m) :: Γ.map Fm.shift
  simpa [Δ,j,s,Syn.shift,subst_choiceData,subst_scalarData,subst_factorData,subst_columns] using
    (choice_body_at (Γ := Δ) leftEntry (s m) (s u) (scalarData (s A) (s B) (s m) (s w)) j).eqTrans
      ((left_entry_at (Γ := Δ) (s A) (s B) (s m) (s w) j (Foundations.RuntimePermutationWords.digit (s m) (s u) j)).eqTrans
        (((factor_body_at (Γ := Δ) (columns (s A) (s m) (s u)) (s m) (s w) j).eqTrans
          (columns_lookup (Γ := Δ) (s A) (s m) (s u) (Foundations.RuntimePermutationWords.digit (s m) (s w) j) j
            (Foundations.RuntimePermutationWords.digit_bound (s m) (s w) j hj) hj)).eqSymm))

/-- The right factors use the choice word in the same column order. -/
theorem right_choice (A B m w u : PTm n) : Γ ⊢[PRAAx]
    choiceProduct rightEntry m m u (scalarData A B m w) ≐ rawProduct B m u := by
  apply GaussianRationalFiniteProduct.product_congr_bounded
  refine .allI (.impI ?_)
  let s : PTm n → PTm (n + 1) := Syn.shift; let j : PTm (n + 1) := var 0; let Δ := lt j (s m) :: Γ.map Fm.shift
  simpa only [Δ,j,s,Syn.shift,subst_choiceData,subst_scalarData,subst_factorData] using
    (choice_body_at (Γ := Δ) rightEntry (s m) (s u) (scalarData (s A) (s B) (s m) (s w)) j).eqTrans
      ((right_entry_at (Γ := Δ) (s A) (s B) (s m) (s w) j (Foundations.RuntimePermutationWords.digit (s m) (s u) j)).eqTrans
        (factor_body_at (Γ := Δ) (s B) (s m) (s u) j).eqSymm)

theorem signed_choice_factor (A B m t u : PTm n) : Γ ⊢[PRAAx]
    inst3 signedChoiceEntry t u (scalarData A B m m) ≐
      qmul (rawProduct B m u) (signedTerm (columns A m u) m t) := by
  let w := wordCode m t
  exact ((signed_choice_at A B m t u).eqTrans
    (qmul_congr (.eqRefl (signPoint m w)) ((choice_product_split m m u (scalarData A B m w)).eqTrans
      (qmul_congr (left_choice A B m w u) (right_choice A B m w u))))).eqTrans
    ((qmul_associative (signPoint m w) (rawProduct (columns A m u) m w) (rawProduct B m u)).eqSymm.eqTrans
      (qmul_commutative _ _))

theorem choice_column (A B m u : PTm n) : Γ ⊢[PRAAx]
    column signedChoiceEntry u (retainedCount m) (scalarData A B m m) ≐
      qmul (rawProduct B m u) (selectedDet A m u) := by
  let N := retainedCount m; let p := pairT (columns A m u) m
  have terms : Γ ⊢[PRAAx] termsEqual (columnBody signedChoiceEntry) (multiplyBody signedBody)
      N (pairT u (scalarData A B m m)) (pairT (rawProduct B m u) p) := by
    refine .allI (.impI ?_)
    let s : PTm n → PTm (n + 1) := Syn.shift; let t : PTm (n + 1) := var 0
    let p' := pairT (columns (s A) (s m) (s u)) (s m); let Δ := lt t (retainedCount (s m)) :: Γ.map Fm.shift
    simpa only [Δ,p',t,s,N,p,Syn.shift,subst_pairT,subst_columns,subst_rawProduct,
      subst_scalarData,Foundations.RuntimePermutationWords.subst_count] using
      (column_entry (Γ := Δ) signedChoiceEntry t (s u) (scalarData (s A) (s B) (s m) (s m))).eqTrans
        ((signed_choice_factor (Γ := Δ) (s A) (s B) (s m) t (s u)).eqTrans
          ((multiply_body_at (Γ := Δ) signedBody (rawProduct (s B) (s m) (s u)) t p').eqTrans
            (qmul_congr (.eqRefl _) (signed_body_at (columns (s A) (s m) (s u)) (s m) t))).eqSymm)
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms).eqTrans
    ((sum_multiply signedBody (rawProduct B m u) N p).eqTrans
      (qmul_congr (.eqRefl (rawProduct B m u)) (scalar_leibniz (columns A m u) m).eqSymm))

open GaussianRationalBlockSums (selectedBody filteredData maskBody mask_zero mask_kept filtered_sum selected_list_at)
open GaussianRationalFubini (columnSumBody column_sum_at)

/-- Read a signed word product before filtering by the permutation test. -/
def wordBody : PTm 2 :=
  qmul (signPoint (sndT (var 1)) (var 0)) (rawProduct (fstT (var 1)) (sndT (var 1)) (var 0))

theorem word_body_at (B m w : PTm n) : Γ ⊢[PRAAx]
    inst2 wordBody w (pairT B m) ≐ qmul (signPoint m w) (rawProduct B m w) := by
  let body : PTm 3 := qmul (signPoint (var 1) (var 2)) (rawProduct (var 0) (var 1) (var 2))
  simpa only [body,wordBody,inst2,inst3,GaussianRationalHorner.subst_qmul,subst_signPoint,
    subst_rawProduct,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
    congrInst3 (Γ := Γ) body (fst_pair B m) (snd_pair B m) (Prf.eqRefl w)

theorem scalar_filtered_word_sum (B m : PTm n) : Γ ⊢[PRAAx]
    scalarSum B m ≐
      GaussianRationalFiniteSum.sum (maskBody wordFilter wordBody) (wordLimit m) (pairT m (pairT B m)) := by
  let N := retainedCount m; let data := filteredData (wordLimit m) m (pairT B m)
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))).eqTrans
    (filtered_sum wordFilter wordBody (wordLimit m) m (pairT B m))
  let s : PTm n → PTm (n + 1) := Syn.shift; let t : PTm (n + 1) := var 0
  let Δ := lt t (retainedCount (s m)) :: Γ.map Fm.shift
  simpa only [Δ,t,s,N,data,Syn.shift,subst_pairT,Foundations.RuntimePermutationWords.subst_horizon,
    GaussianRationalBlockSums.subst_filteredData,Foundations.RuntimePermutationWords.subst_count] using
    (signed_body_at (Γ := Δ) (s B) (s m) t).eqTrans
      (((selected_list_at (Γ := Δ) wordFilter wordBody (wordLimit (s m)) (s m) (pairT (s B) (s m)) t Prf.hyp0).eqTrans
        (word_body_at (Γ := Δ) (s B) (s m) (wordCode (s m) t))).eqSymm)

theorem choice_column_mask (A B m u : PTm n) (hu : Γ ⊢[PRAAx] lt u (wordLimit m)) :
    Γ ⊢[PRAAx]
    column signedChoiceEntry u (retainedCount m) (scalarData A B m m) ≐
      inst2 (multiplyBody (maskBody wordFilter wordBody)) u (pairT (scalarDet A m) (pairT m (pairT B m))) := by
  have final := multiply_body_at (Γ := Γ) (maskBody wordFilter wordBody) (scalarDet A m) u (pairT m (pairT B m))
  refine (choice_column A B m u).eqTrans (.orE (Foundations.RuntimePermutationWords.checker_cases m u) ?_ ?_)
  · exact (qmul_congr (.eqRefl _) (GaussianScalarColumnSelection.selection_nonpermutation A m u hu.wk Prf.hyp0)).eqTrans
      ((qmul_zero_right _).eqTrans ((final.wk.eqTrans ((qmul_congr (.eqRefl _)
        (mask_zero wordFilter wordBody m (pairT B m) u
          (by simpa only [Foundations.RuntimePermutationWords.keep_at] using Prf.hyp0))).eqTrans
        (qmul_zero_right _))).eqSymm))
  · exact (qmul_congr (.eqRefl _) (GaussianScalarColumnSelection.selection_permutation A m u hu.wk Prf.hyp0)).eqTrans
      (((qmul_associative (rawProduct B m u) (signPoint m u) (scalarDet A m)).eqSymm.eqTrans
        ((qmul_commutative _ _).eqTrans (qmul_congr (.eqRefl _) (qmul_commutative _ _)))).eqTrans
        ((final.wk.eqTrans (qmul_congr (.eqRefl _)
          ((mask_kept wordFilter wordBody m (pairT B m) u (by
            rw [Foundations.RuntimePermutationWords.keep_at]
            exact .impI (succ_ne_zero (Prf.hyp1.eqSymm.eqTrans Prf.hyp0)))).eqTrans (word_body_at B m u)))).eqSymm))

theorem scalar_det_multiply (A B m : PTm n) : Γ ⊢[PRAAx]
    scalarDet (matrixProduct A B m) m ≐ qmul (scalarDet A m) (scalarDet B m) := by
  let N := retainedCount m; let mask := maskBody wordFilter wordBody
  refine (GaussianScalarDeterminantExpansion.determinant_choice_sum A B m).eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_).eqTrans
      ((sum_multiply mask (scalarDet A m) (wordLimit m) (pairT m (pairT B m))).eqTrans
        (qmul_congr (.eqRefl _) ((scalar_filtered_word_sum B m).eqSymm.eqTrans (scalar_leibniz B m).eqSymm))))
  ipra_enter [hu]
  let s : PTm n → PTm (n + 1) := Syn.shift; let u : PTm (n + 1) := var 0
  let Δ := lt u (wordLimit (s m)) :: Γ.map Fm.shift
  simpa [Δ,u,s,N,Syn.shift,subst_pairT,Foundations.RuntimePermutationWords.subst_horizon,subst_scalarData,
    GaussianScalarDeterminant.subst_scalarDet,Foundations.RuntimePermutationWords.subst_count] using
    (column_sum_at (Γ := Δ) signedChoiceEntry u (retainedCount (s m)) (scalarData (s A) (s B) (s m) (s m))).eqTrans
      (choice_column_mask (s A) (s B) (s m) u hu)

theorem scalar_det_multiply_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (scalarDet (matrixProduct (var 0) (var 1) (var 2)) (var 2) ≐
      qmul (scalarDet (var 0) (var 2)) (scalarDet (var 1) (var 2))) :=
  closeUniv 3 (scalar_det_multiply _ _ _)

end LeanProofs.IPRA.Analysis.GaussianScalarDeterminantMultiplication
