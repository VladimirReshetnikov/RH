import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiRowBuffer

/-!
# The class of semi-invariant coefficient rows as one bounded formula

Fixed data: a horizon `H`, a radix `b`, a list `Rc` of row colours, a row count `q`, and two
coefficient tables `M` (with `R` rows) and `B` (with `N` rows) on the columns `0, …, H`. A
coefficient row is a buffer `X` of horizon `H`.

* `supportWithin X H M B R N` (condition (S)): every degree `e ≤ H` at which the coefficient of `X` is
  not zero as a Gaussian rational (its canonical recoding is not the zero code) is a degree at which
  some row of `M` or some row of `B` has a nonzero cell, in the same sense. The witness is not asked
  for: `supportCount M B R N e` counts the rows with a nonzero cell at `e`, and the condition is that
  this number is not zero. For the tables of a diagram all rows are filling polynomials of the cell,
  so (S) confines `X` to the monomials of the fillings; it implies condition (W) of
  `SourceCoefficientReductionSemiEuler` once (W) is known for the monomials of the fillings.
* `raisedClass X H b Rc q` (condition (R)): for every row `a < q` and every column ordinal `k ≤ H`
  the column-raising derivation of the colour `Rc[a]` and the column `k` over the rows below `q`
  kills `X`. Colours that no row below `q` has give the zero derivation, and for `k > H` no monomial
  of degree at most `H` contains a variable of the column `k + 1`.
* `semiClass X H b Rc q M B R N` is the conjunction. It is a bounded formula in `X`.
* `annihilated X H V N`: for every `s < N` the sum `Σ_{c ≤ H} X[c] · V[c][s]` is zero, for a table `V`
  with the rows `0, …, H` and `N` columns.
* `rowNull X H`: every coefficient of `X` up to the horizon is zero as a Gaussian rational.
* `uniqueness H b Rc q M B R N V`: every buffer of the class that is annihilated by `V` is null. The
  buffer is universally quantified in the object language. The conditions and the conclusion read
  the coefficients of `X` as Gaussian rationals, so the formula does not depend on the codes that
  represent them.

Proved, for arbitrary terms in an arbitrary context: the readers, and that the buffer of every row
of `M` and of every row of `B` satisfies (S) (`left_row_supported`, `right_row_supported`).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiClass

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qmul subst_qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode subst_recode recode_congr)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open SourceCoefficientReductionSemiColumn (rowVanishes subst_rowVanishes columnDerived columnData subst_columnData)
open SourceCoefficientReductionSemiDerivation (derivedRow subst_derivedRow)
open SourceCoefficientReductionSemiRowBuffer (rowBuffer subst_rowBuffer row_buffer_inside)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst columnDerived [subst_derivedRow, subst_columnData]

/-! ## Condition (S): the support -/

/-- The bit that the cell `(i, e)` of the table of the data is not zero as a Gaussian rational. -/
def nonzeroBody : PTm 2 := monus one (eqb (recode (cell (fstT (var 1)) (var 0) (sndT (var 1)))) qzero)

theorem nonzero_body_at (T e i : PTm n) :
    Γ ⊢[PRAAx] inst2 nonzeroBody i (pairT T e) ≐ monus one (eqb (recode (cell T i e)) qzero) := by
  simp only [nonzeroBody, inst2, PTm.subst_monus, subst_eqb, subst_recode, subst_cell, subst_qzero, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, one, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  have cells : Γ ⊢[PRAAx] cell (fstT (pairT T e)) i (sndT (pairT T e)) ≐ cell T i e := by
    ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [fst_pair T e, .eqRefl i, snd_pair T e]
      using [subst_cell]
  exact congrMonus (.eqRefl _) (Common.congrEqb (recode_congr cells) (.eqRefl _))

/-- The number of the first `R` rows of the table `T` with a nonzero cell at the column `e`. -/
def rowCount (T R e : PTm n) : PTm n := ap2 (sumF nonzeroBody) R (pairT T e)

/-- The number of the rows of `M` and of `B` with a nonzero cell at the column `e`. -/
def supportCount (M B R N e : PTm n) : PTm n := rowCount M R e + rowCount B N e

ipra_subst rowCount [subst_ap2, subst_pairT]
ipra_subst supportCount [PTm.subst_add, subst_rowCount]

/-- If no row has a nonzero cell at the column `e`, the cell of the row `i < R` is zero. -/
theorem cell_zero_of_count (T R e i : PTm n) (hi : Γ ⊢[PRAAx] lt i R) (h : Γ ⊢[PRAAx] rowCount T R e ≐ zero) :
    Γ ⊢[PRAAx] recode (cell T i e) ≐ qzero :=
  Common.eq_of_eqb_compl_zero ((nonzero_body_at T e i).eqSymm.eqTrans
    (le_antisymm (le_congr (.eqRefl _) h (term_le_sum nonzeroBody (x := pairT T e) hi)) (zero_le _)))

/-- Every degree `e ≤ H` with a nonzero coefficient of `X` is a degree at which a row of `M` or a row
of `B` has a nonzero cell. -/
def supportWithin (X H M B R N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift H)) ⟶
    neg (recode (exponentCoefficient (Syn.shift X) (Syn.shift H) (var 0)) ≐ qzero) ⟶
    neg (supportCount (Syn.shift M) (Syn.shift B) (Syn.shift R) (Syn.shift N) (var 0) ≐ zero))

ipra_subst supportWithin [subst_up_shift', subst_lt, subst_neg, subst_recode, subst_exponentCoefficient,
  subst_qzero, subst_supportCount, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

theorem support_within_at (X H M B R N e : PTm n) (h : Γ ⊢[PRAAx] supportWithin X H M B R N)
    (he : Γ ⊢[PRAAx] lt e (succ H)) (hx : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H e) ≐ qzero)) :
    Γ ⊢[PRAAx] neg (supportCount M B R N e ≐ zero) := by
  ipra_elim h at e with [he, hx] using [supportWithin, subst_neg, subst_recode, subst_exponentCoefficient,
    subst_qzero, subst_supportCount, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem left_supported_at (M B R N H i e : PTm n) (hi : Γ ⊢[PRAAx] lt i R)
    (he : Γ ⊢[PRAAx] lt e (succ H))
    (hx : Γ ⊢[PRAAx] neg (recode (exponentCoefficient (rowBuffer M i H) H e) ≐ qzero)) :
    Γ ⊢[PRAAx] neg (supportCount M B R N e ≐ zero) :=
  .impI (.impE hx.wk ((recode_congr (row_buffer_inside M i H e (Order.le_of_lt_succ he))).wk.eqTrans
    (cell_zero_of_count M R e i hi.wk (Common.add_eq_zero_left Prf.hyp0))))

private theorem right_supported_at (M B R N H t e : PTm n) (ht : Γ ⊢[PRAAx] lt t N)
    (he : Γ ⊢[PRAAx] lt e (succ H))
    (hx : Γ ⊢[PRAAx] neg (recode (exponentCoefficient (rowBuffer B t H) H e) ≐ qzero)) :
    Γ ⊢[PRAAx] neg (supportCount M B R N e ≐ zero) :=
  .impI (.impE hx.wk ((recode_congr (row_buffer_inside B t H e (Order.le_of_lt_succ he))).wk.eqTrans
    (cell_zero_of_count B N e t ht.wk (Common.add_eq_zero_right Prf.hyp0))))

/-- The buffer of a row of `M` satisfies condition (S). -/
theorem left_row_supported (M B R N H i : PTm n) (hi : Γ ⊢[PRAAx] lt i R) :
    Γ ⊢[PRAAx] supportWithin (rowBuffer M i H) H M B R N := by
  unfold supportWithin
  ipra_enter [he, hx] with [hi] using [subst_rowBuffer, subst_supportCount, subst_lt, subst_neg, subst_recode,
    subst_exponentCoefficient, subst_qzero, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact left_supported_at _ _ _ _ _ _ (var 0) hi he hx

/-- The buffer of a row of `B` satisfies condition (S). -/
theorem right_row_supported (M B R N H t : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] supportWithin (rowBuffer B t H) H M B R N := by
  unfold supportWithin
  ipra_enter [he, hx] with [ht] using [subst_rowBuffer, subst_supportCount, subst_lt, subst_neg, subst_recode,
    subst_exponentCoefficient, subst_qzero, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact right_supported_at _ _ _ _ _ _ (var 0) ht he hx

/-! ## Condition (R): the column-raising derivations -/

/-- For every column ordinal `k ≤ H` the column-raising derivation of the colour of the row `a` and
the column `k`, over the rows below `q`, kills `X`. -/
def raisedAt (X H b Rc q a : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift H)) ⟶
    rowVanishes (columnDerived (Syn.shift X) (Syn.shift H) (Syn.shift b) (Syn.shift Rc)
      (entry (Syn.shift Rc) (Syn.shift a)) (var 0) (Syn.shift q)) (Syn.shift H))

/-- For every row `a < q` and every column ordinal `k ≤ H` the column-raising derivation of the
colour `Rc[a]` and the column `k`, over the rows below `q`, kills `X`. -/
def raisedClass (X H b Rc q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift q) ⟶
    raisedAt (Syn.shift X) (Syn.shift H) (Syn.shift b) (Syn.shift Rc) (Syn.shift q) (var 0))

ipra_subst raisedAt [subst_up_shift', subst_lt, subst_rowVanishes, subst_columnDerived, subst_entry,
  ConciseIPRA.PTm.subst_succ]
ipra_subst raisedClass [subst_up_shift', subst_lt, subst_raisedAt]

theorem raised_class_at (X H b Rc q a k : PTm n) (h : Γ ⊢[PRAAx] raisedClass X H b Rc q)
    (ha : Γ ⊢[PRAAx] lt a q) (hk : Γ ⊢[PRAAx] lt k (succ H)) :
    Γ ⊢[PRAAx] rowVanishes (columnDerived X H b Rc (entry Rc a) k q) H := by
  have row : Γ ⊢[PRAAx] raisedAt X H b Rc q a := by
    ipra_elim h at a with [ha] using [raisedClass, subst_raisedAt]
  ipra_elim row at k with [hk] using [raisedAt, subst_rowVanishes, subst_columnDerived, subst_entry,
    ConciseIPRA.PTm.subst_succ]

/-! ## The class -/

/-- The class of semi-invariant coefficient rows: conditions (S) and (R). -/
def semiClass (X H b Rc q M B R N : PTm n) : Fm PTm n :=
  supportWithin X H M B R N ⋏ raisedClass X H b Rc q

ipra_subst semiClass [subst_supportWithin, subst_raisedClass]

/-! ## Rows annihilated by a table of functionals -/

/-- The summand of the column `c`: the coefficient of `X` at `c` times the cell `(c, s)` of `V`. -/
def pairingTerm (X H V s c : PTm n) : PTm n := qmul (exponentCoefficient X H c) (cell V c s)

ipra_subst pairingTerm [GaussianRationalHorner.subst_qmul, subst_exponentCoefficient, subst_cell]

/-- The data of the pairing. -/
def pairingData (X H V s : PTm n) : PTm n := pairT X (pairT H (pairT V s))

ipra_subst pairingData [subst_pairT]

/-- The summand program of the pairing. -/
def pairingBody : PTm 2 :=
  pairingTerm (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1))))
    (var 0)

theorem pairing_body_at (X H V s c : PTm n) :
    Γ ⊢[PRAAx] inst2 pairingBody c (pairingData X H V s) ≐ pairingTerm X H V s c := by
  simp only [pairingBody, pairingData, inst2, subst_pairingTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have t1 := snd_pair (Γ := Γ) X (pairT H (pairT V s))
  have t2 := t1.sndE
  ipra_congr (pairingTerm (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair X (pairT H (pairT V s)), t1.fstE, t2.fstE, t2.sndE, .eqRefl c] using [subst_pairingTerm]

/-- The pairing of the buffer `X` of horizon `H` with the column `s` of the table `V`:
`Σ_{c ≤ H} X[c] · V[c][s]`. -/
def pairing (X H V s : PTm n) : PTm n :=
  GaussianRationalFiniteSum.sum pairingBody (succ H) (pairingData X H V s)

ipra_subst pairing [GaussianRationalFiniteSum.subst_sum, subst_pairingData, ConciseIPRA.PTm.subst_succ]

/-- The pairing of `X` with every one of the first `N` columns of `V` is zero. -/
def annihilated (X H V N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ pairing (Syn.shift X) (Syn.shift H) (Syn.shift V) (var 0) ≐ qzero)

ipra_subst annihilated [subst_up_shift', subst_lt, subst_pairing, subst_qzero]

theorem annihilated_at (X H V N s : PTm n) (h : Γ ⊢[PRAAx] annihilated X H V N) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] pairing X H V s ≐ qzero := by
  ipra_elim h at s with [hs] using [annihilated, subst_pairing, subst_qzero]

/-! ## Uniqueness -/

/-- Every coefficient of the buffer `X` up to the horizon `H` is zero as a Gaussian rational. -/
def rowNull (X H : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift H)) ⟶
    recode (exponentCoefficient (Syn.shift X) (Syn.shift H) (var 0)) ≐ qzero)

ipra_subst rowNull [subst_up_shift', subst_lt, subst_recode, subst_exponentCoefficient, subst_qzero,
  ConciseIPRA.PTm.subst_succ]

theorem row_null_at (X H e : PTm n) (h : Γ ⊢[PRAAx] rowNull X H) (he : Γ ⊢[PRAAx] lt e (succ H)) :
    Γ ⊢[PRAAx] recode (exponentCoefficient X H e) ≐ qzero := by
  ipra_elim h at e with [he] using [rowNull, subst_recode, subst_exponentCoefficient, subst_qzero,
    ConciseIPRA.PTm.subst_succ]

/-- Every buffer of the class that is annihilated by `V` is null. -/
def uniqueness (H b Rc q M B R N V : PTm n) : Fm PTm n :=
  .all (semiClass (var 0) (Syn.shift H) (Syn.shift b) (Syn.shift Rc) (Syn.shift q) (Syn.shift M) (Syn.shift B)
      (Syn.shift R) (Syn.shift N) ⟶
    annihilated (var 0) (Syn.shift H) (Syn.shift V) (Syn.shift N) ⟶ rowNull (var 0) (Syn.shift H))

ipra_subst uniqueness [subst_up_shift', subst_semiClass, subst_annihilated, subst_rowNull]

/-- Apply uniqueness to a buffer. -/
theorem uniqueness_at (H b Rc q M B R N V X : PTm n) (h : Γ ⊢[PRAAx] uniqueness H b Rc q M B R N V)
    (member : Γ ⊢[PRAAx] semiClass X H b Rc q M B R N) (zero : Γ ⊢[PRAAx] annihilated X H V N) :
    Γ ⊢[PRAAx] rowNull X H := by
  ipra_elim h at X with [member, zero] using [uniqueness, subst_semiClass, subst_annihilated, subst_rowNull]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiClass
