import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiLowAddress

/-!
# The column-raising derivation of a minor as a double sum over rows and determinant words

For a label matrix `E` and a dimension `m` at a radix `b`, let `C` be the coefficient buffer
`polynomialMinor E b m (horizon E b m)` of horizon `N = m * horizon E b m`.

* `minor_coefficient_words`: at every degree `e` (also above the horizon) the coefficient of `C` is
  the signed sum `signedWordsAtDegree E b m e` over the retained determinant words.
* `wordCell E b m Rc τ k d a t` is the contribution of the row `a` and the word of rank `t` to the
  coefficient of degree `d` of the column-raising derivation of the colour `τ` and the column `k`
  applied to `C`: the scalar of the bit `eqb Rc[a] τ`, times the digit scalar of
  `e = d + (b ^ pairT a (k + 1) - b ^ pairT a k)` at the label `pairT a (k + 1)`, times the signed
  contribution of the word at the degree `e`.
* `raising_sum_cells`: the coefficient of degree `d` of the derivation applied to `C`, over the rows
  below `q`, is the double sum of `wordCell` over the rows `a < q` and the ranks `t < count m`, rows
  first.

The statements are for arbitrary terms in an arbitrary context. The cells are read from the program
`cellBody` with the data `cellData E R b m Rc τ κ k d`; the components `R` and `κ` are not used by
the cells and are carried for the programs of `SourceCoefficientReductionSemiMinor`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiMinorCells

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_inside exponent_outside)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (termsEqual multiplyBody multiply_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (zeroTerms sum_zero_of_terms)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count)
open SourceCoefficientReductionSemiColumn
  (columnData subst_columnData colourBody labelBody colour_body_at label_body_at shift_body_at)
open SourceCoefficientReductionSemiDerivation
  (raisingTerm raisingData subst_raisingData raisingBody raising_body_at raisingSum)
open SourceCoefficientReductionSemiEuler (digitScalar subst_digitScalar eulerCoefficient)
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open TerminalFillingPolynomialMinor
  (polynomialMinor subst_polynomialMinor horizon subst_horizon horizon_covers termAddress term_address_bound
    signedTermAtDegree subst_signedTermAtDegree signed_term_at_other_degree signedBody signed_body_at
    signedWordsAtDegree computed_minor_coefficient_at_degree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "shiftBody" => SourceCoefficientReductionSemiColumn.shiftBody

/-! ## The coefficients of a minor at every degree -/

private theorem word_outside (E b m t e : PTm n) (h : Γ ⊢[PRAAx] lt (m * horizon E b m) e) :
    Γ ⊢[PRAAx] signedTermAtDegree E b m t e ≐ qzero :=
  signed_term_at_other_degree E b m t e
    (Common.ne_of_lt (lt_of_le_of_lt
      (term_address_bound E b m (horizon E b m) (wordCode m t) m (horizon_covers E b m) (le_refl m)) h))

private theorem words_outside (E b m e : PTm n) (h : Γ ⊢[PRAAx] lt (m * horizon E b m) e) :
    Γ ⊢[PRAAx] signedWordsAtDegree E b m e ≐ qzero := by
  refine sum_zero_of_terms signedBody (count m) (pairT E (pairT b (pairT m e))) ?_
  unfold zeroTerms
  ipra_enter [ht] with [h] using [subst_pairT, subst_horizon, PTm.subst_mul, subst_count, subst_lt]
  exact (signed_body_at _ _ _ (var 0) _).eqTrans (word_outside _ _ _ (var 0) _ h)

/-- The coefficient of degree `e` of the minor at its computed horizon is the signed sum over the
retained determinant words whose address is `e`, at every degree. -/
theorem minor_coefficient_words (E b m e : PTm n) :
    Γ ⊢[PRAAx] exponentCoefficient (polynomialMinor E b m (horizon E b m)) (m * horizon E b m) e ≐
      signedWordsAtDegree E b m e := by
  refine .orE (lt_or_le (m * horizon E b m) e) ?_ ?_
  · exact (exponent_outside _ _ _ Prf.hyp0).eqTrans (words_outside E b m e Prf.hyp0).eqSymm
  · exact (exponent_inside _ _ _ Prf.hyp0).eqTrans (computed_minor_coefficient_at_degree E b m e Prf.hyp0)

/-! ## The cells -/

/-- The shift of the degree in the row `a`: `b ^ pairT a (k + 1) - b ^ pairT a k`. -/
def shiftAt (b a k : PTm n) : PTm n := monus (pw b (pairT a (succ k))) (pw b (pairT a k))

ipra_subst shiftAt [PTm.subst_monus, pw, subst_ap2, subst_pairT, ConciseIPRA.PTm.subst_succ]

/-- The contribution of the row `a` and the word of rank `t` to the coefficient of degree `d` of the
column-raising derivation of the colour `τ` and the column `k` applied to the minor. -/
def wordCell (E b m Rc τ k d a t : PTm n) : PTm n :=
  qmul (signed (eqb (entry Rc a) τ) zero)
    (qmul (digitScalar b (pairT a (succ k)) (d + shiftAt b a k))
      (signedTermAtDegree E b m t (d + shiftAt b a k)))

ipra_subst wordCell [GaussianRationalHorner.subst_qmul, subst_signed, subst_eqb, subst_entry, subst_digitScalar,
  subst_signedTermAtDegree, subst_shiftAt, subst_pairT, PTm.subst_add, ConciseIPRA.PTm.subst_succ,
  ConciseIPRA.PTm.subst_zero]

theorem word_cell_congr {E E' b b' m m' Rc Rc' τ τ' k k' d d' a a' t t' : PTm n}
    (hE : Γ ⊢[PRAAx] E ≐ E') (hb : Γ ⊢[PRAAx] b ≐ b') (hm : Γ ⊢[PRAAx] m ≐ m') (hRc : Γ ⊢[PRAAx] Rc ≐ Rc')
    (hτ : Γ ⊢[PRAAx] τ ≐ τ') (hk : Γ ⊢[PRAAx] k ≐ k') (hd : Γ ⊢[PRAAx] d ≐ d') (ha : Γ ⊢[PRAAx] a ≐ a')
    (ht : Γ ⊢[PRAAx] t ≐ t') :
    Γ ⊢[PRAAx] wordCell E b m Rc τ k d a t ≐ wordCell E' b' m' Rc' τ' k' d' a' t' := by
  ipra_congr (wordCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [hE, hb, hm, hRc, hτ, hk, hd, ha, ht] using [subst_wordCell]

/-- The data of the programs: the label matrix, the row list, the radix, the dimension, the row
colours, the colour of the derivation, the colour of the rows, the column ordinal and the degree. -/
def cellData (E R b m Rc τ κ k d : PTm n) : PTm n :=
  pairT E (pairT R (pairT b (pairT m (pairT Rc (pairT τ (pairT κ (pairT k d)))))))

ipra_subst cellData [subst_pairT]

/-- The nine components of the data. -/
def fields (x : PTm n) : Fin 9 → PTm n := pairVectorField 8 x

@[simp] theorem subst_fields {l : ℕ} (σ : Fin n → PTm l) (x : PTm n) (i : Fin 9) :
    Syn.subst σ (fields x i) = fields (Syn.subst σ x) i :=
  subst_pairVectorField σ 8 x i

theorem field_at (E R b m Rc τ κ k d : PTm n) (i : Fin 9) :
    Γ ⊢[PRAAx] fields (cellData E R b m Rc τ κ k d) i ≐ ![E, R, b, m, Rc, τ, κ, k, d] i :=
  pairVectorField_eq 8 ![E, R, b, m, Rc, τ, κ, k, d] (.eqRefl _) i

/-- The cell program: the row index is `a`, the column index is the rank `t`. -/
def cellBody : PTm 3 :=
  wordCell (fields (var 2) 0) (fields (var 2) 2) (fields (var 2) 3) (fields (var 2) 4) (fields (var 2) 5)
    (fields (var 2) 7) (fields (var 2) 8) (var 0) (var 1)

theorem cell_body_at (E R b m Rc τ κ k d a t : PTm n) :
    Γ ⊢[PRAAx] inst3 cellBody a t (cellData E R b m Rc τ κ k d) ≐ wordCell E b m Rc τ k d a t := by
  simp only [cellBody, inst3, subst_wordCell, subst_fields, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact word_cell_congr (field_at E R b m Rc τ κ k d 0) (field_at E R b m Rc τ κ k d 2)
    (field_at E R b m Rc τ κ k d 3) (field_at E R b m Rc τ κ k d 4) (field_at E R b m Rc τ κ k d 5)
    (field_at E R b m Rc τ κ k d 7) (field_at E R b m Rc τ κ k d 8) (.eqRefl a) (.eqRefl t)

/-! ## One row of the double sum -/

private theorem digit_scalar_congr' {b l l' e e' : PTm n} (hl : Γ ⊢[PRAAx] l ≐ l') (he : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] digitScalar b l e ≐ digitScalar b l' e' := by
  ipra_congr (digitScalar (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl b, hl, he] using [subst_digitScalar]

private theorem coefficient_congr (C N : PTm n) {e e' : PTm n} (h : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] exponentCoefficient C N e ≐ exponentCoefficient C N e' := by
  ipra_congr (exponentCoefficient (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl C, .eqRefl N, h]
    using [subst_exponentCoefficient]

/-- The summand of the row `a` of the derivation applied to the minor, with the coefficient of the
minor written as the signed sum over the words. -/
private theorem term_expand (E b m Rc τ k d a : PTm n) :
    Γ ⊢[PRAAx] raisingTerm colourBody labelBody shiftBody (polynomialMinor E b m (horizon E b m))
        (m * horizon E b m) b (columnData b Rc τ k) d a ≐
      qmul (signed (eqb (entry Rc a) τ) zero)
        (qmul (digitScalar b (pairT a (succ k)) (d + shiftAt b a k))
          (signedWordsAtDegree E b m (d + shiftAt b a k))) := by
  have degree : Γ ⊢[PRAAx] d + inst2 shiftBody a (columnData b Rc τ k) ≐ d + shiftAt b a k :=
    congrAdd (.eqRefl d) (shift_body_at b Rc τ k a)
  unfold raisingTerm eulerCoefficient
  exact qmul_congr (colour_body_at b Rc τ k a)
    (qmul_congr (digit_scalar_congr' (label_body_at b Rc τ k a) degree)
      ((coefficient_congr _ _ degree).eqTrans (minor_coefficient_words E b m _)))

private theorem sum_expand (E b m c g e : PTm n) :
    Γ ⊢[PRAAx] qmul c (qmul g (signedWordsAtDegree E b m e)) ≐
      GaussianRationalFiniteSum.sum (multiplyBody (multiplyBody signedBody)) (count m)
        (pairT c (pairT g (pairT E (pairT b (pairT m e))))) :=
  (qmul_congr (.eqRefl c)
    (GaussianRationalFiniteSum.sum_multiply signedBody g (count m) (pairT E (pairT b (pairT m e)))).eqSymm).eqTrans
    (GaussianRationalFiniteSum.sum_multiply (multiplyBody signedBody) c (count m)
      (pairT g (pairT E (pairT b (pairT m e))))).eqSymm

private theorem row_term (E R b m Rc τ κ k d a t : PTm n) :
    Γ ⊢[PRAAx] inst2 (multiplyBody (multiplyBody signedBody)) t
        (pairT (signed (eqb (entry Rc a) τ) zero)
          (pairT (digitScalar b (pairT a (succ k)) (d + shiftAt b a k))
            (pairT E (pairT b (pairT m (d + shiftAt b a k)))))) ≐
      inst3 cellBody (fstT (pairT a (cellData E R b m Rc τ κ k d))) t
        (sndT (pairT a (cellData E R b m Rc τ κ k d))) := by
  rw [← GaussianRationalFubini.row_body_at]
  exact (multiply_body_at (multiplyBody signedBody) _ t _).eqTrans
    ((qmul_congr (.eqRefl _)
      ((multiply_body_at signedBody _ t _).eqTrans (qmul_congr (.eqRefl _) (signed_body_at E b m t _)))).eqTrans
      ((GaussianRationalFubini.row_entry cellBody a t _).eqTrans (cell_body_at E R b m Rc τ κ k d a t)).eqSymm)

/-- The summand of the row `a` of the derivation applied to the minor is the row `a` of the double
sum of the cells. -/
theorem raising_term_row (E R b m Rc τ κ k d a : PTm n) :
    Γ ⊢[PRAAx] raisingTerm colourBody labelBody shiftBody (polynomialMinor E b m (horizon E b m))
        (m * horizon E b m) b (columnData b Rc τ k) d a ≐
      GaussianRationalFubini.row cellBody a (count m) (cellData E R b m Rc τ κ k d) := by
  have terms : Γ ⊢[PRAAx] termsEqual (multiplyBody (multiplyBody signedBody))
      (GaussianRationalFubini.rowBody cellBody) (count m)
      (pairT (signed (eqb (entry Rc a) τ) zero)
        (pairT (digitScalar b (pairT a (succ k)) (d + shiftAt b a k))
          (pairT E (pairT b (pairT m (d + shiftAt b a k))))))
      (pairT a (cellData E R b m Rc τ κ k d)) := by
    unfold termsEqual
    ipra_enter [ht] using [subst_pairT, subst_signed, subst_eqb, subst_entry, subst_digitScalar, subst_shiftAt,
      subst_cellData, subst_count, PTm.subst_add, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact row_term _ _ _ _ _ _ _ _ _ _ (var 0)
  exact (term_expand E b m Rc τ k d a).eqTrans
    ((sum_expand E b m _ _ _).eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms))

/-! ## The double sum -/

private theorem raising_body_row (E R b m Rc τ κ k d a : PTm n) :
    Γ ⊢[PRAAx] inst2 (raisingBody colourBody labelBody shiftBody) a
        (raisingData (polynomialMinor E b m (horizon E b m)) (m * horizon E b m) b (columnData b Rc τ k) d) ≐
      GaussianRationalFubini.row cellBody a (fstT (pairT (count m) (cellData E R b m Rc τ κ k d)))
        (sndT (pairT (count m) (cellData E R b m Rc τ κ k d))) := by
  rw [← GaussianRationalFubini.row_sum_body_at]
  exact (raising_body_at colourBody labelBody shiftBody _ _ _ _ _ a).eqTrans
    ((raising_term_row E R b m Rc τ κ k d a).eqTrans
      (GaussianRationalFubini.row_sum_at cellBody a (count m) _).eqSymm)

/-- The coefficient of degree `d` of the column-raising derivation of the colour `τ` and the column
`k`, over the rows below `q`, applied to the minor: the double sum of the cells over the rows below
`q` and the ranks of the retained words, rows first. -/
theorem raising_sum_cells (E R b m Rc τ κ k q d : PTm n) :
    Γ ⊢[PRAAx] raisingSum colourBody labelBody shiftBody (polynomialMinor E b m (horizon E b m))
        (m * horizon E b m) b (columnData b Rc τ k) q d ≐
      GaussianRationalFubini.rowFirst cellBody q (count m) (cellData E R b m Rc τ κ k d) := by
  have terms : Γ ⊢[PRAAx] termsEqual (raisingBody colourBody labelBody shiftBody)
      (GaussianRationalFubini.rowSumBody cellBody) q
      (raisingData (polynomialMinor E b m (horizon E b m)) (m * horizon E b m) b (columnData b Rc τ k) d)
      (pairT (count m) (cellData E R b m Rc τ κ k d)) := by
    unfold termsEqual
    ipra_enter [ha] using [subst_raisingData, subst_polynomialMinor, subst_horizon, PTm.subst_mul,
      subst_columnData, subst_pairT, subst_count, subst_cellData]
    exact raising_body_row _ _ _ _ _ _ _ _ _ (var 0)
  exact GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiMinorCells
