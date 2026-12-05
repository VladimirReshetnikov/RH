import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageOrbitCofactor
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminantColumnLinearity
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixProductFold
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminantColumnScale

/-! Expand one replacement column of the generated dual trace action
into the literal summands of the matrix product. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageTraceColumnContraction

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_spec)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthAverageOrbitCofactor
  (orbitCramerCoefficientFrom subst_orbitCramerCoefficientFrom orbitCramerReplacementFrom
    subst_orbitCramerReplacementFrom orbit_cramer_replacement_from_at)
open HeckeColengthAverageOrbitMinorSearch (orbitMinorRows subst_orbitMinorRows)
open HeckeColengthCarryCoefficientSum (dotVectorBody dotData dot_vector_body_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAdd (sumVector)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueDeterminant (factorAddition residueDeterminant)
open HeckeColengthResidueDeterminantColumnLinearity (columnAddition residue_determinant_column_add_at)
open HeckeColengthResidueDeterminantColumnScale (scalar_residue_determinant_column_scale)
open HeckeColengthResidueLaplace (scalar_residue_product_coordinate)
open HeckeColengthResidueDeterminantCongruence (residue_determinant_matrix_congr_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProductDims subst_residueMatrixProductDims)
open HeckeColengthResidueMatrixProductFold (matrixCellSum subst_matrixCellSum matrix_product_dims_cell_sum_at)
open HeckeColengthResidueMatrixRelation (equal_residue_matrices_intro matrixEntryContext
  matrix_entry_row_bound matrix_entry_column_bound matrix_entry_digit_bound matrix_entry_hyp shiftThree)
open HeckeColengthResidueMinorBlock (clearedBeforeLastRow residue_determinant_zero_of_zero_column)
open HeckeColengthResidueVectorSumFold (residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalJetResidueProducts (zeroCoordinates zero_coordinates_congr)
open TerminalRowMultiplicity (digitRows digit_rows_at)

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def prefixBody : PTm 3 :=
  let z := var 2
  matrixCellSum (pairVectorField 3 z 0) one (pairVectorField 3 z 1) (pairVectorField 3 z 2)
    (pairVectorField 3 z 3) (var 0) (var 1)

private def matrixProductPrefix (R E G rows cols N : PTm k) : PTm k :=
  table prefixBody rows cols (pairVector 3 ![R,E,G,N])

ipra_subst matrixProductPrefix [subst_table, pairVector, subst_pairT]

private theorem matrix_product_prefix_at (R E G rows cols N i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i rows) (hj : Γ ⊢[PRAAx] lt j cols) :
    Γ ⊢[PRAAx] cell (matrixProductPrefix R E G rows cols N) i j ≐ matrixCellSum R one E G N i j := by
  refine (table_lookup prefixBody rows cols (pairVector 3 ![R,E,G,N]) i j hi hj).eqTrans ?_
  simp only [prefixBody, subst_matrixCellSum, subst_pairVectorField, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  have read (s : Fin 4) : Γ ⊢[PRAAx] pairVectorField 3 (pairVector 3 ![R,E,G,N]) s ≐ ![R,E,G,N] s :=
    pairVectorField_eq 3 ![R,E,G,N] (.eqRefl _) s
  ipra_congr (matrixCellSum (var 0) one (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [read 0, read 1, read 2, read 3, .eqRefl i, .eqRefl j]

private def scalarProductCell (R E G b i j : PTm k) : PTm k :=
  productVector (modulus R) (productTable R one) (width R) (cell E i b) (cell G b j)

ipra_subst scalarProductCell [subst_productVector, modulus, width, subst_productTable, subst_fstT, subst_sndT,
  subst_cell, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private def termBody : PTm 3 :=
  let z := var 2
  scalarProductCell (pairVectorField 3 z 0) (pairVectorField 3 z 1) (pairVectorField 3 z 2)
    (pairVectorField 3 z 3) (var 0) (var 1)

/-- The matrix of one literal inner-index summand of the scalar product. -/
def matrixProductSummand (R E G rows cols b : PTm k) : PTm k :=
  table termBody rows cols (pairVector 3 ![R,E,G,b])

ipra_subst matrixProductSummand [subst_table, pairVector, subst_pairT]

theorem matrix_product_summand_at (R E G rows cols b i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i rows) (hj : Γ ⊢[PRAAx] lt j cols) :
    Γ ⊢[PRAAx] cell (matrixProductSummand R E G rows cols b) i j ≐ scalarProductCell R E G b i j := by
  refine (table_lookup termBody rows cols (pairVector 3 ![R,E,G,b]) i j hi hj).eqTrans ?_
  simp only [termBody, subst_scalarProductCell, subst_pairVectorField, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  have read (s : Fin 4) : Γ ⊢[PRAAx] pairVectorField 3 (pairVector 3 ![R,E,G,b]) s ≐ ![R,E,G,b] s :=
    pairVectorField_eq 3 ![R,E,G,b] (.eqRefl _) s
  ipra_congr (scalarProductCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [read 0, read 1, read 2, read 3, .eqRefl i, .eqRefl j]

private theorem matrix_cell_sum_zero (R E G i j : PTm k) :
    Γ ⊢[PRAAx] matrixCellSum R one E G zero i j ≐ digitRows (modulus R) (width R) zero :=
  residue_vector_sum_fold_zero dotVectorBody (modulus R) (width R) (dotData R one E G i j zero)

private theorem matrix_cell_sum_succ (R E G b i j : PTm k) :
    Γ ⊢[PRAAx] matrixCellSum R one E G (succ b) i j ≐
      sumVector (modulus R) (width R) (matrixCellSum R one E G b i j) (scalarProductCell R E G b i j) := by
  refine (residue_vector_sum_fold_succ dotVectorBody (modulus R) (width R) b
    (dotData R one E G i j zero)).eqTrans ?_
  change Γ ⊢[PRAAx] sumVector (modulus R) (width R) (matrixCellSum R one E G b i j)
    (inst2 dotVectorBody b (dotData R one E G i j zero)) ≐ _
  have summand : Γ ⊢[PRAAx] inst2 dotVectorBody b (dotData R one E G i j zero) ≐
      scalarProductCell R E G b i j := dot_vector_body_at R one E G i j b zero
  ipra_congr (sumVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl (modulus R), .eqRefl (width R), .eqRefl (matrixCellSum R one E G b i j), summand]

private theorem orbit_minor_row_index_bound (K d n w i : PTm k)
    (hRows : Γ ⊢[PRAAx] le one (pw K d)) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] lt (entry (orbitMinorRows K d n w) i) (pw K d) := by
  let s := pw K d
  let label := rem w (pw s n)
  exact lt_congr (residue_word_vector_at s n label i hi).eqSymm (.eqRefl s)
    (divide_spec s (quo label (pw s i)) hRows).andE₂

private theorem prefix_cell_split (R E G rows cols b i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i rows) (hj : Γ ⊢[PRAAx] lt j cols) :
    Γ ⊢[PRAAx] cell (matrixProductPrefix R E G rows cols (succ b)) i j ≐
      sumVector (modulus R) (width R) (cell (matrixProductPrefix R E G rows cols b) i j)
        (cell (matrixProductSummand R E G rows cols b) i j) := by
  refine (matrix_product_prefix_at R E G rows cols (succ b) i j hi hj).eqTrans
    ((matrix_cell_sum_succ R E G b i j).eqTrans ?_)
  ipra_congr (sumVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl (modulus R), .eqRefl (width R),
      (matrix_product_prefix_at R E G rows cols b i j hi hj).eqSymm,
      (matrix_product_summand_at R E G rows cols b i j hi hj).eqSymm]

private theorem replacement_prefix_add (R E G K d n w u b j v : PTm k)
    (hs : Γ ⊢[PRAAx] le one (pw K d)) (hj : Γ ⊢[PRAAx] lt j u) :
    let s := pw K d
    let A := orbitCramerReplacementFrom G (matrixProductPrefix R E G s u b) K d n w j v
    let B := orbitCramerReplacementFrom G (matrixProductSummand R E G s u b) K d n w j v
    let S := orbitCramerReplacementFrom G (matrixProductPrefix R E G s u (succ b)) K d n w j v
    Γ ⊢[PRAAx] columnAddition (modulus R) (width R) S A B n v := by
  intro s A B S
  refine .allI (.impI (.allI (.impI ?_)))
  let sh := fun (z : PTm k) => Syn.shift (Syn.shift z)
  let x : PTm (k+2) := Syn.shift (var 0 : PTm (k+1))
  let y : PTm (k+2) := var 0
  let Δ := lt y (sh n) :: (lt (var 0) (Syn.shift n) :: Γ.map Fm.shift).map Fm.shift
  have hx : Δ ⊢[PRAAx] lt x (sh n) := by
    exact (Order.shift_lt (Prf.hyp0 : lt (var 0) (Syn.shift n) :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift n))).wk
  have hy : Δ ⊢[PRAAx] lt y (sh n) := Prf.hyp0
  let s' := pw (sh K) (sh d)
  have hs' : Δ ⊢[PRAAx] le one s' := by
    simpa only [Δ, s', sh, Syn.shift, pw, subst_ap2] using (Order.shift_one_le (Order.shift_one_le hs).wk).wk
  have hj' : Δ ⊢[PRAAx] lt (sh j) (sh u) := (Order.shift_lt (Order.shift_lt hj).wk).wk
  let i := entry (orbitMinorRows (sh K) (sh d) (sh n) (sh w)) x
  have hi := orbit_minor_row_index_bound (sh K) (sh d) (sh n) (sh w) x hs' hx
  let P := matrixProductPrefix (sh R) (sh E) (sh G) s' (sh u) (sh b)
  let Q := matrixProductSummand (sh R) (sh E) (sh G) s' (sh u) (sh b)
  let V := matrixProductPrefix (sh R) (sh E) (sh G) s' (sh u) (succ (sh b))
  let M (H : PTm (k+2)) := orbitCramerReplacementFrom (sh G) H (sh K) (sh d) (sh n) (sh w) (sh j) (sh v)
  have split := prefix_cell_split (sh R) (sh E) (sh G) s' (sh u) (sh b) i (sh j) hi hj'
  have read (H : PTm (k+2)) := orbit_cramer_replacement_from_at (sh G) H (sh K) (sh d) (sh n)
    (sh w) (sh j) (sh v) x y hx hy
  have same : Δ ⊢[PRAAx] factorAddition (modulus (sh R)) (width (sh R)) (sh v) y
      (cell (M V) x y) (cell (M P) x y) (cell (M Q) x y) := by
    refine .andI (.impI ?_) (.impI ?_)
    · have eq : (y ≐ sh v) :: Δ ⊢[PRAAx] y ≐ sh v := Prf.hyp0
      have left := (read V).wk.eqTrans (sel_one (eqb_of_eq eq))
      have rightP := (read P).wk.eqTrans (sel_one (eqb_of_eq eq))
      have rightQ := (read Q).wk.eqTrans (sel_one (eqb_of_eq eq))
      refine left.eqTrans (split.wk.eqTrans ?_)
      ipra_congr (sumVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl (modulus (sh R)), .eqRefl (width (sh R)), rightP.eqSymm, rightQ.eqSymm]
    · have ne : neg (y ≐ sh v) :: Δ ⊢[PRAAx] neg (y ≐ sh v) := Prf.hyp0
      have left := (read V).wk.eqTrans (sel_zero (eqb_of_ne ne))
      have rightP := (read P).wk.eqTrans (sel_zero (eqb_of_ne ne))
      have rightQ := (read Q).wk.eqTrans (sel_zero (eqb_of_ne ne))
      exact .andI (left.eqTrans rightP.eqSymm) (left.eqTrans rightQ.eqSymm)
  simpa only [Δ, A, B, S, M, P, Q, V, s, s', sh, x, y, Syn.shift, subst_orbitCramerReplacementFrom,
    subst_matrixProductPrefix, subst_matrixProductSummand, modulus, width, subst_fstT, subst_sndT, pw, subst_ap2,
    ConciseIPRA.PTm.subst_succ] using same

private theorem prefix_replacement_zero (R U E G K d n w u j v : PTm k)
    (hs : Γ ⊢[PRAAx] le one (pw K d)) (hj : Γ ⊢[PRAAx] lt j u)
    (hv : Γ ⊢[PRAAx] lt v n) (hl : Γ ⊢[PRAAx] lt zero (width R)) :
    let s := pw K d
    Γ ⊢[PRAAx] orbitCramerCoefficientFrom R U G (matrixProductPrefix R E G s u zero) K d n w j v ≐ zero := by
  intro s
  let A := orbitCramerReplacementFrom G (matrixProductPrefix R E G s u zero) K d n w j v
  refine residue_determinant_zero_of_zero_column (modulus R) (productTable R one) (width R) U A n v zero hv hl
    (.allI (.impI ?_))
  let sh := fun (z : PTm k) => Syn.shift z
  let x : PTm (k+1) := var 0
  let Δ := lt x (sh n) :: Γ.map Fm.shift
  let s' := pw (sh K) (sh d)
  have hs' : Δ ⊢[PRAAx] le one s' := by
    simpa only [Δ, s', sh, Syn.shift, pw, subst_ap2] using (Order.shift_one_le hs).wk
  have hx : Δ ⊢[PRAAx] lt x (sh n) := Prf.hyp0
  let i := entry (orbitMinorRows (sh K) (sh d) (sh n) (sh w)) x
  have hi := orbit_minor_row_index_bound (sh K) (sh d) (sh n) (sh w) x hs' hx
  let P := matrixProductPrefix (sh R) (sh E) (sh G) s' (sh u) zero
  have read := orbit_cramer_replacement_from_at (sh G) P (sh K) (sh d) (sh n) (sh w) (sh j) (sh v)
    x (sh v) hx (Order.shift_lt hv).wk
  have cleared := (read.eqTrans (sel_one (eqb_of_eq (.eqRefl (sh v))))).eqTrans
    ((matrix_product_prefix_at (sh R) (sh E) (sh G) s' (sh u) zero i (sh j) hi (Order.shift_lt hj).wk).eqTrans
      (matrix_cell_sum_zero (sh R) (sh E) (sh G) i (sh j)))
  have z : Δ ⊢[PRAAx] zeroCoordinates (digitRows (modulus (sh R)) (width (sh R)) zero) (width (sh R)) := by
    refine .allI (.impI ?_)
    let q := Syn.shift (modulus (sh R))
    let D := Syn.shift (width (sh R))
    let c : PTm (k+2) := var 0
    let Λ := lt c D :: Δ.map Fm.shift
    have atZero := residue_word_vector_at q D zero c (Prf.hyp0 : Λ ⊢[PRAAx] lt c D)
    have digitZero : Λ ⊢[PRAAx] digit q zero c ≐ zero :=
      (congrAp2 remF (quo_zero (pw q c)) (.eqRefl q)).eqTrans (rem_zero q)
    simpa only [Λ, c, q, D, residueWordVector, Syn.shift, TerminalRowMultiplicity.subst_digitRows,
      ConciseIPRA.PTm.subst_zero] using atZero.eqTrans digitZero
  simpa only [Δ, A, P, s, s', sh, x, Syn.shift, subst_orbitCramerReplacementFrom, subst_matrixProductPrefix,
    modulus, width, subst_fstT, subst_sndT, pw, subst_ap2, ConciseIPRA.PTm.subst_zero] using
      zero_coordinates_congr (width (sh R)) cleared.eqSymm z

/-- One determinant summand from the actual selected minor and product cell. -/
def productCramerSummand (R U E G K d n w u j v b : PTm k) : PTm k :=
  orbitCramerCoefficientFrom R U G (matrixProductSummand R E G (pw K d) u b) K d n w j v

ipra_subst productCramerSummand [subst_orbitCramerCoefficientFrom, subst_matrixProductSummand, pw, subst_ap2]

/-- Parameters shared by the literal determinant summands. -/
def productCramerData (R U E G K d n w u j v : PTm k) : PTm k := pairVector 10 ![R,U,E,G,K,d,n,w,u,j,v]

ipra_subst productCramerData [pairVector, subst_pairT]

/-- The un-reduced finite determinant summand body, with the inner product index free. -/
def productCramerBody : PTm 2 :=
  let x := var 1
  productCramerSummand (pairVectorField 10 x 0) (pairVectorField 10 x 1) (pairVectorField 10 x 2)
    (pairVectorField 10 x 3) (pairVectorField 10 x 4) (pairVectorField 10 x 5) (pairVectorField 10 x 6)
    (pairVectorField 10 x 7) (pairVectorField 10 x 8) (pairVectorField 10 x 9) (pairVectorField 10 x 10) (var 0)

theorem product_cramer_body_at (R U E G K d n w u j v b : PTm k) :
    Γ ⊢[PRAAx] inst2 productCramerBody b (productCramerData R U E G K d n w u j v) ≐
      productCramerSummand R U E G K d n w u j v b := by
  simp only [productCramerBody, inst2, subst_productCramerSummand, subst_pairVectorField,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have read (i : Fin 11) : Γ ⊢[PRAAx] pairVectorField 10 (productCramerData R U E G K d n w u j v) i ≐ ![R,U,E,G,K,d,n,w,u,j,v] i :=
    pairVectorField_eq 10 ![R,U,E,G,K,d,n,w,u,j,v] (.eqRefl _) i
  ipra_congr (productCramerSummand (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) (var 8) (var 9) (var 10) (var 11) : PTm 12)
    with [read 0, read 1, read 2, read 3, read 4, read 5, read 6, read 7, read 8, read 9, read 10, .eqRefl b]

private def prefixCramerCoefficient (R U E G K d n w u j v b : PTm k) : PTm k :=
  orbitCramerCoefficientFrom R U G (matrixProductPrefix R E G (pw K d) u b) K d n w j v

ipra_subst prefixCramerCoefficient [subst_orbitCramerCoefficientFrom, subst_matrixProductPrefix, pw, subst_ap2]

private theorem prefix_cramer_sum (R U E G K d n w u j v N : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus R)) (hl : Γ ⊢[PRAAx] lt zero (width R))
    (hs : Γ ⊢[PRAAx] le one (pw K d)) (hj : Γ ⊢[PRAAx] lt j u) (hv : Γ ⊢[PRAAx] lt v n) :
    Γ ⊢[PRAAx] prefixCramerCoefficient R U E G K d n w u j v N ≐
      rem (ap2 (sumF productCramerBody) N (productCramerData R U E G K d n w u j v)) (modulus R) := by
  let sh := fun (a : PTm k) => Syn.shift a
  let b : PTm (k+1) := var 0
  let z := productCramerData R U E G K d n w u j v
  let I := prefixCramerCoefficient (sh R) (sh U) (sh E) (sh G) (sh K) (sh d)
      (sh n) (sh w) (sh u) (sh j) (sh v) b ≐
    rem (ap2 (sumF productCramerBody) b (sh z)) (sh (modulus R))
  have done : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · have base := prefix_replacement_zero R U E G K d n w u j v hs hj hv hl
      have zsum := (congrAp2 (Γ := Γ) remF (sum_zero productCramerBody z) (.eqRefl (modulus R))).eqTrans (rem_zero _)
      have res : Γ ⊢[PRAAx] prefixCramerCoefficient R U E G K d n w u j v zero ≐
          rem (ap2 (sumF productCramerBody) zero z) (modulus R) := base.eqTrans zsum.eqSymm
      simpa only [I, sh, b, Fm.subst_eq, subst_prefixCramerCoefficient, rem, subst_ap2, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift] using res
    · refine .impI ?_
      let Δ := lt b (sh N) :: I :: Γ.map Fm.shift
      let q := modulus (sh R)
      let z' := productCramerData (sh R) (sh U) (sh E) (sh G) (sh K) (sh d)
        (sh n) (sh w) (sh u) (sh j) (sh v)
      have pos : Δ ⊢[PRAAx] le one q := by
        simpa only [Δ, q, sh, Syn.shift, modulus, subst_fstT] using (Order.shift_one_le hq).wk.wk
      have live : Δ ⊢[PRAAx] lt zero (width (sh R)) := by
        simpa only [Δ, sh, Syn.shift, width, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_zero] using
          (Order.shift_lt hl).wk.wk
      have hrows : Δ ⊢[PRAAx] le one (pw (sh K) (sh d)) := by
        simpa only [Δ, sh, Syn.shift, pw, subst_ap2] using (Order.shift_one_le hs).wk.wk
      have hcol : Δ ⊢[PRAAx] lt (sh j) (sh u) := (Order.shift_lt hj).wk.wk
      have hv' : Δ ⊢[PRAAx] lt (sh v) (sh n) := (Order.shift_lt hv).wk.wk
      let C := prefixCramerCoefficient (sh R) (sh U) (sh E) (sh G) (sh K) (sh d)
        (sh n) (sh w) (sh u) (sh j) (sh v)
      let B := productCramerSummand (sh R) (sh U) (sh E) (sh G) (sh K) (sh d)
        (sh n) (sh w) (sh u) (sh j) (sh v) b
      have add := replacement_prefix_add (sh R) (sh E) (sh G) (sh K) (sh d) (sh n) (sh w) (sh u)
        b (sh j) (sh v) hrows hcol
      have step : Δ ⊢[PRAAx] C (succ b) ≐ rem (C b + B) q :=
        residue_determinant_column_add_at q (productTable (sh R) one) (width (sh R)) (sh U) _ _ _
          (sh n) (sh v) zero pos live hv' add
      let S := ap2 (sumF productCramerBody) b z'
      have old : Δ ⊢[PRAAx] C b ≐ rem S q := by
        simpa only [Δ, I, sh, C, S, q, z, z', Syn.shift, subst_productCramerData, modulus, subst_fstT] using
          (Prf.hyp0.wk : Δ ⊢[PRAAx] I)
      have term : Δ ⊢[PRAAx] inst2 productCramerBody b z' ≐ B :=
        product_cramer_body_at (sh R) (sh U) (sh E) (sh G) (sh K) (sh d) (sh n) (sh w) (sh u) (sh j) (sh v) b
      have qSucc := Common.pos_of_one_le pos
      have result := step.eqTrans
        ((rem_add_congr qSucc (rem_eq_of_eq_rem qSucc old) (.eqRefl (rem B q))).eqTrans
          (congrAp2 remF ((congrAdd (.eqRefl S) term.eqSymm).eqTrans
            (sum_succ' productCramerBody b z').eqSymm) (.eqRefl q)))
      have fitted : Δ ⊢[PRAAx] C (succ b) ≐
          rem (ap2 (sumF productCramerBody) (succ b) (sh z)) (sh (modulus R)) := by
        simpa only [sh, z', q, z, Syn.shift, subst_productCramerData, modulus, subst_fstT] using result
      simpa only [I, sh, b, C, Fm.subst_eq, subst_prefixCramerCoefficient, rem, subst_ap2,
        subst_repl_shift, Syn.subst_var, Syn.repl_zero] using fitted
  simpa only [I, sh, b, Fm.subst_eq, subst_prefixCramerCoefficient, rem, subst_ap2, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] using done

/-- The literal selected replacement determinant for a matrix product is
the finite sum of the replacement determinants for its original inner-index
summands, in the same packet and with the original selected orbit rows. -/
theorem orbit_cramer_matrix_product_expansion (R U E G K d n w u j v N : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus R)) (hl : Γ ⊢[PRAAx] lt zero (width R))
    (hs : Γ ⊢[PRAAx] le one (pw K d)) (hj : Γ ⊢[PRAAx] lt j u) (hv : Γ ⊢[PRAAx] lt v n) :
    let s := pw K d
    Γ ⊢[PRAAx] orbitCramerCoefficientFrom R U G (residueMatrixProductDims R one E G s N u) K d n w j v ≐
      rem (ap2 (sumF productCramerBody) N (productCramerData R U E G K d n w u j v)) (modulus R) := by
  intro s
  let q := modulus R
  let D := width R
  let P := residueMatrixProductDims R one E G s N u
  let F := matrixProductPrefix R E G s u N
  let A := orbitCramerReplacementFrom G P K d n w j v
  let B := orbitCramerReplacementFrom G F K d n w j v
  have matchDet : Γ ⊢[PRAAx] orbitCramerCoefficientFrom R U G P K d n w j v ≐
      prefixCramerCoefficient R U E G K d n w u j v N := by
    refine residue_determinant_matrix_congr_at q (productTable R one) D U A B n zero hq hl
      (equal_residue_matrices_intro q D n A B ?_)
    let Δ := matrixEntryContext D n Γ
    let sh := fun (a : PTm k) => shiftThree a
    let x : PTm (k+3) := var 2
    let y : PTm (k+3) := var 1
    let z : PTm (k+3) := var 0
    let s' := pw (sh K) (sh d)
    let P' := residueMatrixProductDims (sh R) one (sh E) (sh G) s' (sh N) (sh u)
    let F' := matrixProductPrefix (sh R) (sh E) (sh G) s' (sh u) (sh N)
    let rep (X : PTm (k+3)) := orbitCramerReplacementFrom (sh G) X (sh K) (sh d) (sh n) (sh w) (sh j) (sh v)
    have hx : Δ ⊢[PRAAx] lt x (sh n) := matrix_entry_row_bound D n
    have hy : Δ ⊢[PRAAx] lt y (sh n) := matrix_entry_column_bound D n
    have hz : Δ ⊢[PRAAx] lt z (width (sh R)) := by
      simpa only [D, Δ, sh, z, shiftThree, Syn.shift, width, subst_fstT, subst_sndT] using
        (matrix_entry_digit_bound (Γ := Γ) D n)
    have pos : Δ ⊢[PRAAx] le one (modulus (sh R)) := by
      simpa only [Δ, sh, Fm.shift, subst_le, shiftThree, Syn.shift, modulus, subst_fstT, one,
        ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using matrix_entry_hyp D n hq
    have hrows : Δ ⊢[PRAAx] le one s' := by
      simpa only [Δ, s', sh, Fm.shift, subst_le, shiftThree, Syn.shift, pw, subst_ap2, one,
        ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using matrix_entry_hyp D n hs
    have hcol : Δ ⊢[PRAAx] lt (sh j) (sh u) := by
      simpa only [Δ, sh, Fm.shift, subst_lt, shiftThree, Syn.shift] using matrix_entry_hyp D n hj
    let i := entry (orbitMinorRows (sh K) (sh d) (sh n) (sh w)) x
    have hi := orbit_minor_row_index_bound (sh K) (sh d) (sh n) (sh w) x hrows hx
    have product := matrix_product_dims_cell_sum_at (sh R) one (sh E) (sh G)
      s' (sh N) (sh u) i (sh j) z pos hi hcol hz
    have prefixRead := entry_congr (matrix_product_prefix_at (sh R) (sh E) (sh G)
      s' (sh u) (sh N) i (sh j) hi hcol) (.eqRefl z)
    have left := orbit_cramer_replacement_from_at (sh G) P' (sh K) (sh d) (sh n)
      (sh w) (sh j) (sh v) x y hx hy
    have right := orbit_cramer_replacement_from_at (sh G) F' (sh K) (sh d) (sh n)
      (sh w) (sh j) (sh v) x y hx hy
    have same : Δ ⊢[PRAAx] entry (cell (rep P') x y) z ≐ entry (cell (rep F') x y) z := by
      refine .orE (eq_or_ne y (sh v)) ?_ ?_
      · have here : (y ≐ sh v) :: Δ ⊢[PRAAx] y ≐ sh v := Prf.hyp0
        have a := entry_congr (left.wk.eqTrans (sel_one (eqb_of_eq here))) (.eqRefl z)
        have b := entry_congr (right.wk.eqTrans (sel_one (eqb_of_eq here))) (.eqRefl z)
        exact a.eqTrans ((product.wk.eqTrans prefixRead.wk.eqSymm).eqTrans b.eqSymm)
      · have away : neg (y ≐ sh v) :: Δ ⊢[PRAAx] neg (y ≐ sh v) := Prf.hyp0
        have a := left.wk.eqTrans (sel_zero (eqb_of_ne away))
        have b := right.wk.eqTrans (sel_zero (eqb_of_ne away))
        exact entry_congr (a.eqTrans b.eqSymm) (.eqRefl z)
    simpa only [D, q, A, B, P, F, s, Δ, sh, x, y, z, P', F', rep, s', shiftThree, Syn.shift, rem,
      modulus, subst_fstT, subst_residueMatrixProductDims, subst_matrixProductPrefix, subst_orbitCramerReplacementFrom,
      ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, pw, subst_ap2] using
        congrAp2 remF same (.eqRefl (modulus (sh R)))
  exact matchDet.eqTrans (prefix_cramer_sum R U E G K d n w u j v N hq hl hs hj hv)

/-- The selected replacement determinant for one product summand is
the selected replacement determinant for its left column, multiplied
by the right entry of the original product. -/
theorem product_cramer_summand_scale (R U E G K d n w u j v b : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one)
    (hs : Γ ⊢[PRAAx] le one (pw K d)) (hj : Γ ⊢[PRAAx] lt j u) (hv : Γ ⊢[PRAAx] lt v n) :
    Γ ⊢[PRAAx] productCramerSummand R U E G K d n w u j v b ≐
      rem (entry (cell G b j) zero * orbitCramerCoefficientFrom R U G E K d n w b v) (modulus R) := by
  let S := matrixProductSummand R E G (pw K d) u b
  refine scalar_residue_determinant_column_scale R U (orbitCramerReplacementFrom G S K d n w j v)
    (orbitCramerReplacementFrom G E K d n w b v) n v (entry (cell G b j) zero) hq hD hv
    (.allI (.impI (.allI (.impI ?_))))
  let sh := fun (a : PTm k) => Syn.shift (Syn.shift a)
  let x : PTm (k+2) := Syn.shift (var 0 : PTm (k+1))
  let y : PTm (k+2) := var 0
  let Δ := lt y (sh n) :: (lt (var 0) (Syn.shift n) :: Γ.map Fm.shift).map Fm.shift
  have hx : Δ ⊢[PRAAx] lt x (sh n) := by
    exact (Order.shift_lt (Prf.hyp0 : lt (var 0) (Syn.shift n) :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift n))).wk
  have hy : Δ ⊢[PRAAx] lt y (sh n) := Prf.hyp0
  let s := pw (sh K) (sh d)
  let T := matrixProductSummand (sh R) (sh E) (sh G) s (sh u) (sh b)
  let i := entry (orbitMinorRows (sh K) (sh d) (sh n) (sh w)) x
  have hs' : Δ ⊢[PRAAx] le one s := by
    simpa only [Δ, s, sh, Syn.shift, pw, subst_ap2] using (Order.shift_one_le (Order.shift_one_le hs).wk).wk
  have hi := orbit_minor_row_index_bound (sh K) (sh d) (sh n) (sh w) x hs' hx
  have hj' : Δ ⊢[PRAAx] lt (sh j) (sh u) := (Order.shift_lt (Order.shift_lt hj).wk).wk
  have hq' : Δ ⊢[PRAAx] le two (modulus (sh R)) := by
    simpa only [Δ, sh, Fm.shift, subst_le, Syn.shift, modulus, subst_fstT, two, one,
      ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using hq.shift.wk.shift.wk
  have hD' : Δ ⊢[PRAAx] width (sh R) ≐ one := by
    simpa only [Δ, sh, Fm.shift, Fm.subst_eq, Syn.shift, width, subst_fstT, subst_sndT, one,
      ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using hD.shift.wk.shift.wk
  let l := entry (cell (sh E) i (sh b)) zero
  let r := entry (cell (sh G) (sh b) (sh j)) zero
  let q := modulus (sh R)
  have mul : Δ ⊢[PRAAx] entry (cell T i (sh j)) zero ≐ rem (r*l) q :=
    (entry_congr (matrix_product_summand_at (sh R) (sh E) (sh G) s (sh u) (sh b) i (sh j) hi hj')
      (.eqRefl zero)).eqTrans
    ((scalar_residue_product_coordinate (sh R) (cell (sh E) i (sh b)) (cell (sh G) (sh b) (sh j)) hq' hD').eqTrans
      (congrAp2 remF (mul_comm l r) (.eqRefl q)))
  have left := orbit_cramer_replacement_from_at (sh G) T (sh K) (sh d) (sh n) (sh w) (sh j) (sh v) x y hx hy
  have right := orbit_cramer_replacement_from_at (sh G) (sh E) (sh K) (sh d) (sh n) (sh w) (sh b) (sh v) x y hx hy
  refine .andI (.impI ?_) (.impI ?_)
  · have same : (y ≐ sh v) :: Δ ⊢[PRAAx] y ≐ sh v := Prf.hyp0
    have a := entry_congr (left.wk.eqTrans (sel_one (eqb_of_eq same))) (.eqRefl zero)
    have b := entry_congr (right.wk.eqTrans (sel_one (eqb_of_eq same))) (.eqRefl zero)
    have result := a.eqTrans (mul.wk.eqTrans (congrAp2 remF (congrMul (.eqRefl r) b.eqSymm) (.eqRefl q)))
    simpa only [Δ, sh, x, y, q, r, S, T, s, Syn.shift, subst_orbitCramerReplacementFrom, subst_matrixProductSummand,
      subst_entry, subst_cell, modulus, subst_fstT, pw, subst_ap2, rem, ConciseIPRA.PTm.subst_zero] using result
  · have other : neg (y ≐ sh v) :: Δ ⊢[PRAAx] neg (y ≐ sh v) := Prf.hyp0
    have a := left.wk.eqTrans (sel_zero (eqb_of_ne other))
    have b := right.wk.eqTrans (sel_zero (eqb_of_ne other))
    simpa only [Δ, sh, x, y, S, T, s, Syn.shift, subst_orbitCramerReplacementFrom, subst_matrixProductSummand,
      pw, subst_ap2] using entry_congr (a.eqTrans b.eqSymm) (.eqRefl zero)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageTraceColumnContraction
