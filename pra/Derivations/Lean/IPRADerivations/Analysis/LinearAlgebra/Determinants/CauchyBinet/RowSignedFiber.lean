import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowFiberWords
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowMinor
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarRectangularDeterminant

/-!
# The signed contribution of one row-subset fiber

Fix the chosen rows in their subset order and run the actual retained
permutation program. The right factors, with the permutation sign, sum
to the determinant of the selected row minor. Moving the same
permutation through the selected columns of the left matrix supplies
precisely that sign.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSignedFiber

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul subst_qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct (recodeBody product_congr_bounded product_recode recode_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (multiplyBody multiply_body_at sum_multiply)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianReciprocalHorner (qmul_associative)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra (qmul_commutative)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalValueEquality (equal_values_of_recode_equal)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode retained_word)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (signPoint subst_signPoint)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant
  (scalarDet scalarCellsEqual scalar_det_congr scalar_leibniz signed_body_at subst_scalarDet
    rawProduct subst_factorData factor_body_at)
open LeanProofs.IPRA.Analysis.GaussianScalarColumnSelection
  (columns subst_columns columns_lookup cell_congr selection_permutation)
open LeanProofs.IPRA.Analysis.GaussianScalarRectangularDeterminant
  (selectedColumns subst_selectedColumns selected_columns_lookup rightProduct subst_rightProduct
    right_product_factor_at orderedBody orderedData subst_orderedData ordered_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalTupleExpansion (choiceProduct choiceBody subst_choiceData)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalarData subst_scalarData)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantExpansion (rightEntry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (digit count subst_count digit_bound retained_bound checker_reflection)
open TerminalRowMultiplicity (digitRows subst_digitRows digit_rows_at)
open TerminalRowMinor (rowMinor subst_rowMinor row_minor_at)
open TerminalRowFiberWords (permutedWord subst_permutedWord permuted_word_at)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem raw_product_of_permuted_word (B b N s w : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] rawProduct (rowMinor B (digitRows b N s) N) N w ≐
      rightProduct B b N (permutedWord b N s w) := by
  unfold rawProduct rightProduct choiceProduct
  let f := choiceBody rightEntry
  let data := LeanProofs.IPRA.Analysis.GaussianRationalTupleExpansion.choiceData b (permutedWord b N s w) (scalarData zero B zero zero)
  refine (product_congr_bounded _ (recodeBody f) N _ data (.allI (.impI ?_))).eqTrans
    (product_recode f N data)
  let sh (v : PTm n) := Syn.shift v
  let Δ := lt (var 0) (sh N) :: Γ.map Fm.shift
  let P := digitRows (sh b) (sh N) (sh s); let u := permutedWord (sh b) (sh N) (sh s) (sh w)
  have hk := digit_bound (sh N) (sh w) (var 0) (Prf.hyp0 : Δ ⊢[PRAAx] _)
  simpa only [f, data, Δ, sh, P, u, Syn.shift, subst_factorData, subst_rowMinor,
    subst_digitRows, subst_choiceData, subst_scalarData, subst_permutedWord, recode_body_at,
    ConciseIPRA.PTm.subst_zero] using
    ((factor_body_at (Γ := Δ) (rowMinor (sh B) P (sh N)) (sh N) (sh w) (var 0)).eqTrans
      (row_minor_at (sh B) P hk Prf.hyp0)).eqTrans (recode_congr
      ((cell_congr (.eqRefl (sh B)) ((digit_rows_at (sh b) (sh s) hk).eqTrans
        (permuted_word_at (sh b) (sh N) (sh s) (sh w) (var 0) (Order.shift_one_le hb).wk Prf.hyp0).eqSymm)
        (.eqRefl (var 0))).eqTrans (right_product_factor_at (sh B) (sh b) u (var 0)).eqSymm))

private def rightFiberData (B b N s : PTm n) : PTm n := pairT B (pairT b (pairT N s))

ipra_subst rightFiberData [subst_pairT]

private def rightFiberTerm (B b N s t : PTm n) : PTm n :=
  qmul (signPoint N (wordCode N t)) (rightProduct B b N (permutedWord b N s (wordCode N t)))

ipra_subst rightFiberTerm [subst_qmul, subst_signPoint, subst_wordCode, subst_rightProduct, subst_permutedWord]

private def rightFiberBody : PTm 2 :=
  rightFiberTerm (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (sndT (sndT (sndT (var 1)))) (var 0)

private theorem right_fiber_at (B b N s t : PTm n) :
    Γ ⊢[PRAAx] inst2 rightFiberBody t (rightFiberData B b N s) ≐ rightFiberTerm B b N s t := by
  simp only [rightFiberBody, inst2, subst_rightFiberTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have rest : Γ ⊢[PRAAx] sndT (rightFiberData B b N s) ≐ pairT b (pairT N s) := snd_pair _ _
  ipra_congr (rightFiberTerm (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair _ _, rest.fstE, rest.sndE.fstE, rest.sndE.sndE, .eqRefl t]
    using [subst_rightFiberTerm, rightFiberData]

/-- The signed sum of the right factors for this fixed subset word. -/
def rightFiberSum (B b N s : PTm n) : PTm n :=
  LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum rightFiberBody (count N) (rightFiberData B b N s)

/-- The actual signed permutation fiber recovers the right row-minor determinant. -/
theorem right_fiber_sum_eq (B b N s : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] rightFiberSum B b N s ≐ scalarDet (rowMinor B (digitRows b N s) N) N := by
  refine (LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))).eqTrans
    (scalar_leibniz _ _).eqSymm
  let sh (v : PTm n) := Syn.shift v
  let Δ := lt (var 0) (count (sh N)) :: Γ.map Fm.shift
  let M := rowMinor (sh B) (digitRows (sh b) (sh N) (sh s)) (sh N)
  simpa only [Δ, sh, M, Syn.shift, subst_rightFiberData, subst_rowMinor, subst_digitRows,
    subst_count, subst_pairT] using
    (right_fiber_at (Γ := Δ) (sh B) (sh b) (sh N) (sh s) (var 0)).eqTrans
      ((qmul_congr (.eqRefl _) (raw_product_of_permuted_word (Γ := Δ) (sh B) (sh b) (sh N) (sh s)
        (wordCode (sh N) (var 0)) (Order.shift_one_le hb).wk).eqSymm).eqTrans
        (signed_body_at M (sh N) (var 0)).eqSymm)

private theorem left_columns_readback (A b N s w : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] scalarCellsEqual (selectedColumns A b N (permutedWord b N s w))
      (columns (selectedColumns A b N s) N w) N := by
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (v : PTm n) := Syn.shift (Syn.shift v)
  let Δ := lt (var 0) (sh N) :: (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt (var 1) (sh N) :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift N) Prf.hyp0).wk
  have positive : Δ ⊢[PRAAx] le one (sh b) := (Order.shift_one_le (Order.shift_one_le hb).wk).wk
  simpa only [Δ, sh, Syn.shift, Syn.subst_subst, Syn.subst_var, Fin.succ_zero_eq_one,
    subst_selectedColumns, subst_permutedWord, subst_columns] using
    equal_values_of_recode_equal _ _ (recode_congr
      (((selected_columns_lookup (sh A) (sh b) (sh N) (permutedWord (sh b) (sh N) (sh s) (sh w)) (var 1) (var 0) hi Prf.hyp0).eqTrans
        (cell_congr (.eqRefl _) (.eqRefl _) (permuted_word_at (sh b) (sh N) (sh s) (sh w) (var 0) positive Prf.hyp0))).eqTrans
        ((columns_lookup (selectedColumns (sh A) (sh b) (sh N) (sh s)) (sh N) (sh w) (var 1) (var 0) hi Prf.hyp0).eqTrans
          (selected_columns_lookup (sh A) (sh b) (sh N) (sh s) (var 1) (digit (sh N) (sh w) (var 0)) hi
            (digit_bound (sh N) (sh w) (var 0) Prf.hyp0))).eqSymm))

/-- Reordering a chosen subset of left columns contributes the determinant's actual permutation sign. -/
theorem left_columns_of_permuted_word (A b N s t : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (ht : Γ ⊢[PRAAx] lt t (count N)) :
    Γ ⊢[PRAAx] scalarDet (selectedColumns A b N (permutedWord b N s (wordCode N t))) N ≐
      qmul (signPoint N (wordCode N t)) (scalarDet (selectedColumns A b N s) N) :=
  (scalar_det_congr _ _ _ (left_columns_readback A b N s (wordCode N t) hb)).eqTrans
    (selection_permutation (selectedColumns A b N s) N (wordCode N t) (retained_bound N t ht)
      ((checker_reflection N (wordCode N t)).iffMpr (retained_word N t ht)))

/-- Data for a fixed subset word and its two input tables. -/
def orderedFiberData (A B b N s : PTm n) : PTm n := pairT A (rightFiberData B b N s)

ipra_subst orderedFiberData [subst_pairT, subst_rightFiberData]

private def orderedFiberTerm (A B b N s t : PTm n) : PTm n :=
  inst2 orderedBody (permutedWord b N s (wordCode N t)) (orderedData A B b N)

ipra_subst orderedFiberTerm [subst_inst2, subst_permutedWord, subst_wordCode, subst_orderedData]

/-- The original ordered summand at a retained permutation of the fixed subset. -/
def orderedFiberBody : PTm 2 :=
  let d := sndT (var 1)
  orderedFiberTerm (fstT (var 1)) (fstT d) (fstT (sndT d)) (fstT (sndT (sndT d)))
    (sndT (sndT (sndT d))) (var 0)

private theorem ordered_fiber_at (A B b N s t : PTm n) :
    Γ ⊢[PRAAx] inst2 orderedFiberBody t (orderedFiberData A B b N s) ≐ orderedFiberTerm A B b N s t := by
  simp only [orderedFiberBody, inst2, subst_orderedFiberTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have inner : Γ ⊢[PRAAx] sndT (orderedFiberData A B b N s) ≐ pairT B (pairT b (pairT N s)) := snd_pair _ _
  ipra_congr (orderedFiberTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [fst_pair _ _, inner.fstE, inner.sndE.fstE, inner.sndE.sndE.fstE, inner.sndE.sndE.sndE, .eqRefl t]
    using [subst_orderedFiberTerm, orderedFiberData]

/-- The fiber summand is the original ordered summand of the composed word. -/
theorem ordered_fiber_body_at (A B b N s t : PTm n) :
    Γ ⊢[PRAAx] inst2 orderedFiberBody t (orderedFiberData A B b N s) ≐
      inst2 orderedBody (permutedWord b N s (wordCode N t)) (orderedData A B b N) :=
  ordered_fiber_at A B b N s t

/-- Sum the original ordered summand once for each permutation of a fixed subset word. -/
def orderedFiberSum (A B b N s : PTm n) : PTm n :=
  LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum orderedFiberBody (count N) (orderedFiberData A B b N s)

/-- The complete ordered fiber of this subset contributes the product of the two actual minor determinants. -/
theorem ordered_fiber_sum_eq (A B b N s : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] orderedFiberSum A B b N s ≐ qmul (scalarDet (selectedColumns A b N s) N)
      (scalarDet (rowMinor B (digitRows b N s) N) N) := by
  let d := scalarDet (selectedColumns A b N s) N
  refine ((LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ (multiplyBody rightFiberBody) _ _
    (pairT d (rightFiberData B b N s)) (.allI (.impI ?_))).eqTrans
    (sum_multiply rightFiberBody d (count N) (rightFiberData B b N s))).eqTrans
    (qmul_congr (.eqRefl _) (right_fiber_sum_eq B b N s hb))
  let sh (v : PTm n) := Syn.shift v
  let Δ := lt (var 0) (count (sh N)) :: Γ.map Fm.shift
  let L := scalarDet (selectedColumns (sh A) (sh b) (sh N) (sh s)) (sh N)
  let w := wordCode (sh N) (var 0); let u := permutedWord (sh b) (sh N) (sh s) w
  let r := rightProduct (sh B) (sh b) (sh N) u
  simpa only [Δ, sh, d, L, Syn.shift, subst_orderedFiberData, subst_pairT,
    subst_rightFiberData, subst_selectedColumns, subst_scalarDet, subst_count] using
    ((ordered_fiber_at (Γ := Δ) (sh A) (sh B) (sh b) (sh N) (sh s) (var 0)).eqTrans
      (ordered_body_at (sh A) (sh B) (sh b) (sh N) u)).eqTrans
      ((qmul_congr (left_columns_of_permuted_word (sh A) (sh b) (sh N) (sh s) (var 0) (Order.shift_one_le hb).wk Prf.hyp0)
        (.eqRefl r)).eqTrans
        (((qmul_congr (qmul_commutative (Γ := Δ) (signPoint (sh N) w) L) (.eqRefl r)).eqTrans
          (qmul_associative L (signPoint (sh N) w) r)).eqTrans
          ((multiply_body_at (Γ := Δ) rightFiberBody L (var 0) (rightFiberData (sh B) (sh b) (sh N) (sh s))).eqTrans
            (qmul_congr (.eqRefl _) (right_fiber_at (sh B) (sh b) (sh N) (sh s) (var 0)))).eqSymm))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSignedFiber
