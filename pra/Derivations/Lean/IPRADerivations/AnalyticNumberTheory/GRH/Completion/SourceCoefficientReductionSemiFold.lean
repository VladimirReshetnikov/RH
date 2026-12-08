import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiColumn

/-!
# A derivation that kills a filling prefix and the next column kills the longer prefix

`fillingPolynomial F b (succ d)` is the product of the buffer `fillingPolynomial F b d` of the first
`d` columns of the filling `F` and the buffer `columnMinor (entry F d) b` of the minor of the column
`d`. For a family of derivations of `SourceCoefficientReductionSemiDerivation`:

* `fold_raising_sum`: the coefficient of degree `e` of the derivation applied to the prefix of
  `d + 1` columns is `productSum` of the prefix of `d` columns and the minor of the column `d`, at
  every degree;
* `derivation_kills_fold_step`: at a positive radix, if the shifts of the family are below the powers
  of its labels (`shiftsBelow`), the digit hypothesis of the product rule holds at every degree up to
  the horizon of the longer prefix (`foldSplits`), and the derivation kills the prefix of `d` columns
  and the minor of the column `d`, then it kills the prefix of `d + 1` columns;
* `column_raising_kills_fold_step`: the same for the column-raising derivation of a colour, for which
  `shiftsBelow` is proved.

The statements are for arbitrary terms in an arbitrary context. Not proved here: `foldSplits` for the
fillings of a diagram, and that the column-raising derivation kills the minor of a filling column.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiFold

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (termsEqual)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open SourceCoefficientReductionPivotConvolution (filling_coefficient_convolution)
open SourceCoefficientReductionPivotPrefix (columnMinor subst_columnMinor columnDegree subst_columnDegree)
open SourceCoefficientReductionSemiColumn
  (rowVanishes subst_rowVanishes derivation_kills_product columnData column_shifts_below columnDerived)
open SourceCoefficientReductionSemiDerivation
  (raisingTerm raisingData subst_raisingData raisingBody raising_body_at raisingSum derivedRow subst_derivedRow
    derived_row_coefficient productTerm productData subst_productData productBody product_body_at productSum
    shiftsBelow subst_shiftsBelow familySplits subst_familySplits)
open SourceCoefficientReductionSemiEuler (eulerCoefficient)
open TerminalFillingPolynomialProduct
  (fillingPolynomial subst_fillingPolynomial fillingHorizon subst_fillingHorizon)

variable {n : ℕ} {Γ : List (Fm PTm n)} (cB lB dB : PTm 2)

/-! ## The derivation on the longer prefix -/

private theorem fold_term (F b d y e a : PTm n) :
    Γ ⊢[PRAAx] inst2 (raisingBody cB lB dB) a
        (raisingData (fillingPolynomial F b (succ d)) (fillingHorizon F b (succ d)) b y e) ≐
      inst2 (productBody cB lB dB) a
        (productData (fillingPolynomial F b d) (columnMinor (entry F d) b) (fillingHorizon F b d)
          (columnDegree (entry F d) b) b y e) := by
  have termEq : Γ ⊢[PRAAx]
      raisingTerm cB lB dB (fillingPolynomial F b (succ d)) (fillingHorizon F b (succ d)) b y e a ≐
        productTerm cB lB dB (fillingPolynomial F b d) (columnMinor (entry F d) b) (fillingHorizon F b d)
          (columnDegree (entry F d) b) b y e a := by
    unfold raisingTerm eulerCoefficient productTerm
    exact qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) (filling_coefficient_convolution F b d _))
  exact (raising_body_at cB lB dB _ _ b y e a).eqTrans
    (termEq.eqTrans (product_body_at cB lB dB _ _ _ _ b y e a).eqSymm)

/-- The coefficient of degree `e` of the derivation applied to the prefix of `d + 1` columns is the
derivation sum of the product of the prefix of `d` columns and the minor of the column `d`. -/
theorem fold_raising_sum (F b d y K e : PTm n) :
    Γ ⊢[PRAAx] raisingSum cB lB dB (fillingPolynomial F b (succ d)) (fillingHorizon F b (succ d)) b y K e ≐
      productSum cB lB dB (fillingPolynomial F b d) (columnMinor (entry F d) b) (fillingHorizon F b d)
        (columnDegree (entry F d) b) b y K e := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  unfold termsEqual
  ipra_enter [ha] using [subst_raisingData, subst_productData, subst_fillingPolynomial, subst_fillingHorizon,
    subst_columnMinor, subst_columnDegree, subst_entry, ConciseIPRA.PTm.subst_succ]
  exact fold_term cB lB dB (Syn.shift F) (Syn.shift b) (Syn.shift d) (Syn.shift y) (Syn.shift e) (var 0)

/-! ## The digit hypothesis at every degree -/

/-- The digit hypothesis of the product rule for the prefix of `d` columns and the minor of the
column `d`, for every row of the family, at every degree up to the horizon of the prefix of `d + 1`
columns. -/
def foldSplits (F b d y K : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (fillingHorizon (Syn.shift F) (Syn.shift b) (succ (Syn.shift d)))) ⟶
    familySplits lB dB (fillingPolynomial (Syn.shift F) (Syn.shift b) (Syn.shift d))
      (columnMinor (entry (Syn.shift F) (Syn.shift d)) (Syn.shift b))
      (fillingHorizon (Syn.shift F) (Syn.shift b) (Syn.shift d))
      (columnDegree (entry (Syn.shift F) (Syn.shift d)) (Syn.shift b)) (Syn.shift b) (Syn.shift y)
      (Syn.shift K) (var 0))

ipra_subst foldSplits [subst_up_shift', subst_lt, subst_familySplits, subst_fillingPolynomial,
  subst_fillingHorizon, subst_columnMinor, subst_columnDegree, subst_entry, ConciseIPRA.PTm.subst_succ,
  Syn.subst_shift, Syn.shift_subst]

theorem fold_splits_at (F b d y K e : PTm n) (h : Γ ⊢[PRAAx] foldSplits lB dB F b d y K)
    (he : Γ ⊢[PRAAx] lt e (succ (fillingHorizon F b (succ d)))) :
    Γ ⊢[PRAAx] familySplits lB dB (fillingPolynomial F b d) (columnMinor (entry F d) b) (fillingHorizon F b d)
      (columnDegree (entry F d) b) b y K e := by
  ipra_elim h at e with [he] using [foldSplits, subst_familySplits, subst_fillingPolynomial,
    subst_fillingHorizon, subst_columnMinor, subst_columnDegree, subst_entry, ConciseIPRA.PTm.subst_succ]

/-! ## The step -/

private theorem fold_coefficient_zero (F b d y K e : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (shifts : Γ ⊢[PRAAx] shiftsBelow lB dB b y K) (splits : Γ ⊢[PRAAx] foldSplits lB dB F b d y K)
    (he : Γ ⊢[PRAAx] lt e (succ (fillingHorizon F b (succ d))))
    (hP : Γ ⊢[PRAAx] rowVanishes (derivedRow cB lB dB (fillingPolynomial F b d) (fillingHorizon F b d) b y K)
      (fillingHorizon F b d))
    (hQ : Γ ⊢[PRAAx] rowVanishes
      (derivedRow cB lB dB (columnMinor (entry F d) b) (columnDegree (entry F d) b) b y K)
      (columnDegree (entry F d) b)) :
    Γ ⊢[PRAAx] exponentCoefficient
        (derivedRow cB lB dB (fillingPolynomial F b (succ d)) (fillingHorizon F b (succ d)) b y K)
        (fillingHorizon F b (succ d)) e ≐ qzero :=
  (derived_row_coefficient cB lB dB _ _ b y K e).eqTrans
    ((fold_raising_sum cB lB dB F b d y K e).eqTrans
      (derivation_kills_product cB lB dB _ _ _ _ b y K e hb shifts
        (fold_splits_at lB dB F b d y K e splits he) hP hQ))

/-- At a positive radix, under `shiftsBelow` and the digit hypothesis `foldSplits`: a finite sum of
derivations that kills the prefix of `d` columns of a filling and the minor of its column `d` kills
the prefix of `d + 1` columns. -/
theorem derivation_kills_fold_step (F b d y K : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (shifts : Γ ⊢[PRAAx] shiftsBelow lB dB b y K) (splits : Γ ⊢[PRAAx] foldSplits lB dB F b d y K)
    (hP : Γ ⊢[PRAAx] rowVanishes (derivedRow cB lB dB (fillingPolynomial F b d) (fillingHorizon F b d) b y K)
      (fillingHorizon F b d))
    (hQ : Γ ⊢[PRAAx] rowVanishes
      (derivedRow cB lB dB (columnMinor (entry F d) b) (columnDegree (entry F d) b) b y K)
      (columnDegree (entry F d) b)) :
    Γ ⊢[PRAAx] rowVanishes
      (derivedRow cB lB dB (fillingPolynomial F b (succ d)) (fillingHorizon F b (succ d)) b y K)
      (fillingHorizon F b (succ d)) := by
  unfold rowVanishes
  ipra_enter [he] with [hb, shifts, splits, hP, hQ] using [subst_foldSplits, subst_shiftsBelow,
    subst_rowVanishes, subst_derivedRow, subst_fillingPolynomial, subst_fillingHorizon, subst_columnMinor,
    subst_columnDegree, subst_entry, ConciseIPRA.PTm.subst_succ, PTm.subst_pred]
  exact fold_coefficient_zero cB lB dB (Syn.shift F) (Syn.shift b) (Syn.shift d) (Syn.shift y) (Syn.shift K)
    (var 0) hb shifts splits he hP hQ

/-- The step for the column-raising derivation of the colour `τ` and the column `k` over the rows
below `q`: at a positive radix, under the digit hypothesis, if it kills the prefix of `d` columns of
a filling and the minor of its column `d`, it kills the prefix of `d + 1` columns. -/
theorem column_raising_kills_fold_step (F b d Rc τ k q : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (splits : Γ ⊢[PRAAx] foldSplits SourceCoefficientReductionSemiColumn.labelBody
      SourceCoefficientReductionSemiColumn.shiftBody F b d (columnData b Rc τ k) q)
    (hP : Γ ⊢[PRAAx] rowVanishes (columnDerived (fillingPolynomial F b d) (fillingHorizon F b d) b Rc τ k q)
      (fillingHorizon F b d))
    (hQ : Γ ⊢[PRAAx] rowVanishes
      (columnDerived (columnMinor (entry F d) b) (columnDegree (entry F d) b) b Rc τ k q)
      (columnDegree (entry F d) b)) :
    Γ ⊢[PRAAx] rowVanishes
      (columnDerived (fillingPolynomial F b (succ d)) (fillingHorizon F b (succ d)) b Rc τ k q)
      (fillingHorizon F b (succ d)) :=
  derivation_kills_fold_step SourceCoefficientReductionSemiColumn.colourBody
    SourceCoefficientReductionSemiColumn.labelBody SourceCoefficientReductionSemiColumn.shiftBody F b d
    (columnData b Rc τ k) q hb
    (column_shifts_below b Rc τ k q) splits hP hQ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiFold
