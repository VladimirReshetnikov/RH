import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueCommutatorSum

/-!
# The commutator of the column-raising derivation and the column-lowering operator on buffers

For a radix `b`, row colours `Rc`, a colour `τ`, a column ordinal `k` and a row count `q` let

* `E C = columnDerived C N b Rc τ k q` be the buffer of the column-raising derivation
  `Σ_a x_{a,k} ∂/∂x_{a,k+1}` applied to a buffer `C` of horizon `N`
  (`SourceCoefficientReductionSemiColumn`), and
* `F C = loweredRow C N L b Rc τ k q` be the buffer of horizon `L` of the column-lowering operator
  `Σ_a x_{a,k+1} ∂/∂x_{a,k}` applied to `C` (`SourceCoefficientReductionUniqueLowering`), with the
  coefficients `loweringSum C N b Rc τ k q d`,

both over the rows `a < q` of the colour `τ`.

`commutator`: for a buffer `Y` of horizon `N` and every degree `d`,

    (E (F Y))[d] + colourDigits b Rc τ (k + 1) q d · Y[d] ≐ (F (E Y))[d] + colourDigits b Rc τ k q d · Y[d],

where `(E (F Y))[d]` is the coefficient of degree `d` of `columnDerived (loweredRow Y N L …) L …`,
`(F (E Y))[d]` is `loweringSum (columnDerived Y N …) N … d`, and `colourDigits b Rc τ j q d` is the
multiplicity `Σ_{a < q} eqb Rc[a] τ · dg b (pairT a j) d` of the variables of the colour `τ` and the
column `j` in the degree `d`. The hypotheses are:

* the radix is positive;
* `supportFree Y N b Rc τ k q`: at every degree with a nonzero coefficient of `Y`, the digits at
  the labels of the columns `k` and `k + 1` of the rows of the colour `τ` are below `b - 1`;
* `shiftsCovered N L b k q`: `N + (b ^ pairT a (k + 1) - b ^ pairT a k) ≤ L` for every row `a < q`,
  so that the buffer of horizon `L` holds all coefficients of `F Y`.

On a buffer whose degrees have the weights `λ_k`, `λ_{k+1}` this is `[E, F] Y = (λ_k - λ_{k+1}) Y`,
written without subtraction. The statement is unconditional, for arbitrary terms in an arbitrary
context.

Also proved: `lowered_row_coefficient` (under `shiftsCovered` the coefficient of `loweredRow` is
`loweringSum` at every degree), `raising_sum_cells` and `lowering_sum_cells` (the two compositions
as the double sums of `SourceCoefficientReductionUniqueCommutatorSum`).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueCommutator

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qadd qmul subst_qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (termsEqual multiplyBody multiply_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (zeroTerms sum_zero_of_terms)
open LeanProofs.IPRA.Analysis.GaussianRationalFubini
  (rowBody row_entry row rowSumBody row_sum_at rowFirst columnBody column_entry column columnSumBody
    column_sum_at columnFirst)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open SourceCoefficientReductionSemiColumn
  (columnDerived columnData subst_columnData colourBody labelBody colour_body_at label_body_at shift_body_at)
open SourceCoefficientReductionSemiDerivation
  (raisingTerm raisingData subst_raisingData raisingBody raising_body_at raisingSum derivedRow subst_derivedRow
    derived_row_coefficient)
open SourceCoefficientReductionSemiEuler (digitScalar eulerCoefficient subst_eulerCoefficient)
open SourceCoefficientReductionSignedScalar (signed)
open SourceCoefficientReductionUniqueCommutatorSum
open SourceCoefficientReductionUniqueDigitMoves (moveShift subst_moveShift)
open SourceCoefficientReductionUniqueLowering
open SourceCoefficientReductionUniqueMoveCells (shiftOf raiseTerm efCell feCell)
open SourceCoefficientReductionUniqueWeight (colourDigits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "shiftBody" => SourceCoefficientReductionSemiColumn.shiftBody

ipra_subst columnDerived [subst_derivedRow, subst_columnData]

/-! ## Scalars in front of a finite sum -/

private theorem scaled_term (t : PTm 2) (S T x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (multiplyBody (multiplyBody t)) i (pairT S (pairT T x)) ≐ qmul S (qmul T (inst2 t i x)) :=
  (multiply_body_at (multiplyBody t) S i (pairT T x)).eqTrans
    (qmul_congr (.eqRefl S) (multiply_body_at t T i x))

private theorem scaled_sum (t : PTm 2) (S T x m : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (multiplyBody (multiplyBody t)) m (pairT S (pairT T x)) ≐
      qmul S (qmul T (GaussianRationalFiniteSum.sum t m x)) :=
  (GaussianRationalFiniteSum.sum_multiply (multiplyBody t) S m (pairT T x)).eqTrans
    (qmul_congr (.eqRefl S) (GaussianRationalFiniteSum.sum_multiply t T m x))

private theorem row_sum_read (t : PTm 3) (i M x : PTm n) :
    Γ ⊢[PRAAx] row t i (fstT (pairT M x)) (sndT (pairT M x)) ≐ row t i M x := by
  rw [← GaussianRationalFubini.row_sum_body_at]
  exact row_sum_at t i M x

private theorem column_sum_read (t : PTm 3) (j M x : PTm n) :
    Γ ⊢[PRAAx] column t j (fstT (pairT M x)) (sndT (pairT M x)) ≐ column t j M x := by
  rw [← GaussianRationalFubini.column_sum_body_at]
  exact column_sum_at t j M x

/-! ## The explicit summand of the raising derivation -/

private theorem euler_congr (C N b : PTm n) {l l' e e' : PTm n} (hl : Γ ⊢[PRAAx] l ≐ l')
    (he : Γ ⊢[PRAAx] e ≐ e') : Γ ⊢[PRAAx] eulerCoefficient C N b l e ≐ eulerCoefficient C N b l' e' := by
  ipra_congr (eulerCoefficient (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl C, .eqRefl N, .eqRefl b, hl, he] using [subst_eulerCoefficient]

/-- The summand of the row `a` of the column-raising derivation, in explicit form. -/
theorem raising_term_explicit (C N b Rc τ k x a : PTm n) :
    Γ ⊢[PRAAx] raisingTerm colourBody labelBody shiftBody C N b (columnData b Rc τ k) x a ≐
      raiseTerm C N b Rc τ k x a :=
  qmul_congr (colour_body_at b Rc τ k a)
    (euler_congr C N b (label_body_at b Rc τ k a) (congrAdd (.eqRefl x) (shift_body_at b Rc τ k a)))

/-! ## The coefficients of the lowered buffer at every degree -/

/-- The horizon `L` is at least the horizon `N` plus the shift of every row below `q`. -/
def shiftsCovered (N L b k q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift q) ⟶
    le (Syn.shift N + moveShift (Syn.shift b) (pairT (var 0) (Syn.shift k)) (pairT (var 0) (succ (Syn.shift k))))
      (Syn.shift L))

ipra_subst shiftsCovered [subst_up_shift', subst_lt, subst_le, PTm.subst_add, subst_moveShift, subst_pairT,
  ConciseIPRA.PTm.subst_succ]

theorem shifts_covered_at (N L b k q a : PTm n) (h : Γ ⊢[PRAAx] shiftsCovered N L b k q)
    (ha : Γ ⊢[PRAAx] lt a q) : Γ ⊢[PRAAx] le (N + shiftOf b k a) L := by
  ipra_elim h at a with [ha] using [shiftsCovered, subst_le, PTm.subst_add, subst_moveShift, subst_pairT,
    ConciseIPRA.PTm.subst_succ]

private theorem beyond (N s e : PTm n) (h : Γ ⊢[PRAAx] lt (N + s) e) : Γ ⊢[PRAAx] lt N (monus e s) := by
  have split := eq_add_of_le h
  have whole : Γ ⊢[PRAAx] e ≐ (succ N + monus e (succ (N + s))) + s := split.eqTrans (by ipra_ring)
  exact le_congr (.eqRefl _) ((congrMonus whole (.eqRefl s)).eqTrans (add_monus _ _)).eqSymm
    (le_add_right (succ N) _)

private theorem outside_term (C N L b Rc τ k q e a : PTm n) (covered : Γ ⊢[PRAAx] shiftsCovered N L b k q)
    (he : Γ ⊢[PRAAx] lt L e) (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] loweringTerm C N b Rc τ k e a ≐ qzero :=
  lowering_term_null C N b Rc τ k e a
    (exponent_outside C N _ (beyond N (shiftOf b k a) e
      (lt_of_le_of_lt (shifts_covered_at N L b k q a covered ha) he)))

/-- Under `shiftsCovered` the coefficient of the lowered buffer is the lowering sum at every
degree. -/
theorem lowered_row_coefficient (C N L b Rc τ k q e : PTm n) (covered : Γ ⊢[PRAAx] shiftsCovered N L b k q) :
    Γ ⊢[PRAAx] exponentCoefficient (loweredRow C N L b Rc τ k q) L e ≐ loweringSum C N b Rc τ k q e := by
  refine .orE (lt_or_le L e) ?_ (lowered_row_inside C N L b Rc τ k q e Prf.hyp0)
  have he : lt L e :: Γ ⊢[PRAAx] lt L e := Prf.hyp0
  have covered' : lt L e :: Γ ⊢[PRAAx] shiftsCovered N L b k q := covered.wk
  refine (exponent_outside _ _ _ he).eqTrans (sum_zero_of_terms loweringBody q _ ?_).eqSymm
  unfold zeroTerms
  ipra_enter [ha] with [covered', he] using [subst_shiftsCovered, subst_lt, subst_loweringData]
  exact (lowering_body_at _ _ _ _ _ _ _ (var 0)).eqTrans
    (outside_term _ _ _ _ _ _ _ _ _ (var 0) covered' he ha)

/-! ## The raising derivation of the lowered buffer -/

section Compositions

variable (Y N L b Rc τ k q d : PTm n)

private theorem ef_row_term (a a' : PTm n) :
    Γ ⊢[PRAAx] inst2 (multiplyBody (multiplyBody loweringBody)) a'
        (pairT (signed (eqb (entry Rc a) τ) zero)
          (pairT (digitScalar b (pairT a (succ k)) (d + shiftOf b k a))
            (loweringData Y N b Rc τ k (d + shiftOf b k a)))) ≐
      inst2 (rowBody efBody) a' (pairT a (loweringData Y N b Rc τ k d)) :=
  (scaled_term loweringBody _ _ _ a').eqTrans
    ((qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) (lowering_body_at Y N b Rc τ k _ a'))).eqTrans
      ((row_entry efBody a a' _).eqTrans (ef_body_at Y N b Rc τ k d a a')).eqSymm)

/-- The summand of the row `a` of the raising derivation applied to the lowered buffer is the sum of
the cells of the row `a`. -/
private theorem ef_row (a : PTm n) (covered : Γ ⊢[PRAAx] shiftsCovered N L b k q) :
    Γ ⊢[PRAAx] raisingTerm colourBody labelBody shiftBody (loweredRow Y N L b Rc τ k q) L b
        (columnData b Rc τ k) d a ≐ row efBody a q (loweringData Y N b Rc τ k d) := by
  have terms : Γ ⊢[PRAAx] termsEqual (multiplyBody (multiplyBody loweringBody)) (rowBody efBody) q
      (pairT (signed (eqb (entry Rc a) τ) zero)
        (pairT (digitScalar b (pairT a (succ k)) (d + shiftOf b k a))
          (loweringData Y N b Rc τ k (d + shiftOf b k a))))
      (pairT a (loweringData Y N b Rc τ k d)) :=
    .allI (.impI (by
      simpa only [Syn.shift, subst_pairT, subst_loweringData, SourceCoefficientReductionSignedScalar.subst_signed,
        subst_eqb, subst_entry, SourceCoefficientReductionSemiEuler.subst_digitScalar, PTm.subst_add,
        subst_moveShift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using
        ef_row_term (Γ := lt (var 0) (Syn.shift q) :: Γ.map Fm.shift) (Syn.shift Y) (Syn.shift N) (Syn.shift b)
          (Syn.shift Rc) (Syn.shift τ) (Syn.shift k) (Syn.shift d) (Syn.shift a) (var 0)))
  exact (raising_term_explicit _ L b Rc τ k d a).eqTrans
    ((qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _)
      (lowered_row_coefficient Y N L b Rc τ k q _ covered))).eqTrans
      ((scaled_sum loweringBody _ _ _ q).eqSymm.eqTrans
        (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms)))

/-- The coefficient of degree `d` of the raising derivation applied to the lowered buffer is the
double sum of the cells `efCell`. -/
theorem raising_sum_cells (covered : Γ ⊢[PRAAx] shiftsCovered N L b k q) :
    Γ ⊢[PRAAx] raisingSum colourBody labelBody shiftBody (loweredRow Y N L b Rc τ k q) L b
        (columnData b Rc τ k) q d ≐ rowFirst efBody q q (loweringData Y N b Rc τ k d) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  unfold termsEqual
  ipra_enter [ha] with [covered] using [subst_shiftsCovered, subst_raisingData, subst_loweredRow, subst_columnData,
    subst_pairT, subst_loweringData]
  exact (raising_body_at colourBody labelBody shiftBody _ _ _ _ _ (var 0)).eqTrans
    ((ef_row _ _ _ _ _ _ _ _ _ (var 0) covered).eqTrans (row_sum_read efBody (var 0) _ _).eqSymm)

/-! ## The lowering operator of the raised buffer -/

private theorem fe_column_term (a' a : PTm n) :
    Γ ⊢[PRAAx] inst2 (multiplyBody (multiplyBody (raisingBody colourBody labelBody shiftBody))) a
        (pairT (signed (loweringBit b Rc τ k d a') zero)
          (pairT (digitScalar b (pairT a' k) (monus d (shiftOf b k a')))
            (raisingData Y N b (columnData b Rc τ k) (monus d (shiftOf b k a'))))) ≐
      inst2 (columnBody feBody) a (pairT a' (loweringData Y N b Rc τ k d)) :=
  (scaled_term (raisingBody colourBody labelBody shiftBody) _ _ _ a).eqTrans
    ((qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _)
      ((raising_body_at colourBody labelBody shiftBody Y N b _ _ a).eqTrans
        (raising_term_explicit Y N b Rc τ k _ a)))).eqTrans
      ((column_entry feBody a a' _).eqTrans (fe_body_at Y N b Rc τ k d a a')).eqSymm)

/-- The summand of the row `a'` of the lowering operator applied to the raised buffer is the sum of
the cells of the row `a'`. -/
private theorem fe_column (a' : PTm n) :
    Γ ⊢[PRAAx] loweringTerm (columnDerived Y N b Rc τ k q) N b Rc τ k d a' ≐
      column feBody a' q (loweringData Y N b Rc τ k d) := by
  have terms : Γ ⊢[PRAAx] termsEqual (multiplyBody (multiplyBody (raisingBody colourBody labelBody shiftBody)))
      (columnBody feBody) q
      (pairT (signed (loweringBit b Rc τ k d a') zero)
        (pairT (digitScalar b (pairT a' k) (monus d (shiftOf b k a')))
          (raisingData Y N b (columnData b Rc τ k) (monus d (shiftOf b k a')))))
      (pairT a' (loweringData Y N b Rc τ k d)) :=
    .allI (.impI (by
      simpa only [Syn.shift, subst_pairT, subst_loweringData, subst_raisingData, subst_columnData,
        SourceCoefficientReductionSignedScalar.subst_signed, subst_loweringBit,
        SourceCoefficientReductionSemiEuler.subst_digitScalar, PTm.subst_monus, subst_moveShift,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using
        fe_column_term (Γ := lt (var 0) (Syn.shift q) :: Γ.map Fm.shift) (Syn.shift Y) (Syn.shift N) (Syn.shift b)
          (Syn.shift Rc) (Syn.shift τ) (Syn.shift k) (Syn.shift d) (Syn.shift a') (var 0)))
  exact (qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _)
      (derived_row_coefficient colourBody labelBody shiftBody Y N b (columnData b Rc τ k) q _))).eqTrans
    ((scaled_sum (raisingBody colourBody labelBody shiftBody) _ _ _ q).eqSymm.eqTrans
      (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms))

/-- The coefficient of degree `d` of the lowering operator applied to the raised buffer is the
double sum of the cells `feCell`. -/
theorem lowering_sum_cells :
    Γ ⊢[PRAAx] loweringSum (columnDerived Y N b Rc τ k q) N b Rc τ k q d ≐
      columnFirst feBody q q (loweringData Y N b Rc τ k d) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  unfold termsEqual
  ipra_enter [ha] using [subst_loweringData, subst_columnDerived, subst_pairT]
  exact (lowering_body_at _ _ _ _ _ _ _ (var 0)).eqTrans
    ((fe_column _ _ _ _ _ _ _ _ (var 0)).eqTrans (column_sum_read feBody (var 0) _ _).eqSymm)

/-! ## The commutator -/

/-- The commutator of the column-raising derivation `E` and the column-lowering operator `F` at the
coefficient of degree `d`: `(E (F Y))[d] + λ_{k+1}(d) · Y[d] ≐ (F (E Y))[d] + λ_k(d) · Y[d]`, where
`λ_j(d)` is the multiplicity of the variables of the colour `τ` and the column `j` in `d`. -/
theorem commutator (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (free : Γ ⊢[PRAAx] supportFree Y N b Rc τ k q)
    (covered : Γ ⊢[PRAAx] shiftsCovered N L b k q) :
    Γ ⊢[PRAAx] qadd
        (exponentCoefficient (columnDerived (loweredRow Y N L b Rc τ k q) L b Rc τ k q) L d)
        (qmul (signed (colourDigits b Rc τ (succ k) q d) zero) (exponentCoefficient Y N d)) ≐
      qadd (loweringSum (columnDerived Y N b Rc τ k q) N b Rc τ k q d)
        (qmul (signed (colourDigits b Rc τ k q d) zero) (exponentCoefficient Y N d)) :=
  (qadd_congr
    ((derived_row_coefficient colourBody labelBody shiftBody _ L b (columnData b Rc τ k) q d).eqTrans
      (raising_sum_cells Y N L b Rc τ k q d covered)) (.eqRefl _)).eqTrans
    ((commutator_sum Y N b Rc τ k q d hb free).eqTrans
      (qadd_congr (lowering_sum_cells Y N b Rc τ k q d).eqSymm (.eqRefl _)))

end Compositions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueCommutator
