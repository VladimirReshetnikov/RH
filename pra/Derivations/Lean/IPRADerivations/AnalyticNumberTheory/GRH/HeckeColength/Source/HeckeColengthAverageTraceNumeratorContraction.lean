import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageTraceColumnContraction
import IPRADerivations.Core.Fubini

/-! Exchange the selected trace numerator's Cramer-column sum and the
native dual matrix product's inner sum. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageTraceNumeratorContraction

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_spec)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA (rowB oB pB oB_at fubini inst2_rowB congrInst3)
open HeckeColengthAverageOrbitBorder (orbitMinorTable subst_orbitMinorTable)
open HeckeColengthAverageOrbitCofactor (orbitCramerCoefficientFrom orbitCramerReplacementFrom
  subst_orbitCramerReplacementFrom orbit_cramer_replacement_from_at)
open HeckeColengthAverageOrbitMinorSearch (orbitMinorRows orbitMinorColumns subst_orbitMinorColumns)
open HeckeColengthAverageSelectedTrace (select_orbit_minor_at)
open HeckeColengthAverageTraceColumnContraction (productCramerBody productCramerData subst_productCramerData
  productCramerSummand subst_productCramerSummand product_cramer_body_at orbit_cramer_matrix_product_expansion)
open HeckeColengthAverageTraceNumerator (replaceActionColumn subst_replaceActionColumn replace_action_column_at
  orbitTraceNumerator orbit_trace_numerator_as_residue_sum)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueDeterminantCongruence (residue_determinant_matrix_congr_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProductDims subst_residueMatrixProductDims)
open HeckeColengthResidueMatrixRelation (equal_residue_matrices_intro matrixEntryContext
  matrix_entry_row_bound matrix_entry_column_bound shiftThree)
open HeckeColengthSelectedDeterminant (residue_word_vector_at)

set_option autoImplicit false
set_option maxHeartbeats 640000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem replacement_selected_product_at (R U G P K d n w v : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus R)) (hl : Γ ⊢[PRAAx] lt zero (width R)) :
    let A := orbitMinorTable G K d n w
    let C := orbitMinorTable P K d n w
    let j := entry (orbitMinorColumns K d n w) v
    Γ ⊢[PRAAx] entry (residueDeterminant (modulus R) (productTable R one) (width R) U
      (replaceActionColumn A C n v) n) zero ≐ orbitCramerCoefficientFrom R U G P K d n w j v := by
  intro A C j
  let q := modulus R
  let D := width R
  let P₁ := replaceActionColumn A C n v
  let P₂ := orbitCramerReplacementFrom G P K d n w j v
  refine residue_determinant_matrix_congr_at q (productTable R one) D U P₁ P₂ n zero hq hl
    (equal_residue_matrices_intro q D n P₁ P₂ ?_)
  let Δ := matrixEntryContext D n Γ
  let sh := fun (a : PTm k) => shiftThree a
  let x : PTm (k+3) := var 2
  let y : PTm (k+3) := var 1
  let z : PTm (k+3) := var 0
  let A' := orbitMinorTable (sh G) (sh K) (sh d) (sh n) (sh w)
  let C' := orbitMinorTable (sh P) (sh K) (sh d) (sh n) (sh w)
  let rows := orbitMinorRows (sh K) (sh d) (sh n) (sh w)
  let cols := orbitMinorColumns (sh K) (sh d) (sh n) (sh w)
  let j' := entry cols (sh v)
  have hx : Δ ⊢[PRAAx] lt x (sh n) := matrix_entry_row_bound D n
  have hy : Δ ⊢[PRAAx] lt y (sh n) := matrix_entry_column_bound D n
  have left := replace_action_column_at A' C' (sh n) (sh v) x y hx hy
  have right := orbit_cramer_replacement_from_at (sh G) (sh P) (sh K) (sh d) (sh n) (sh w) j' (sh v) x y hx hy
  have selected := select_orbit_minor_at (sh P) rows cols (sh n) x y hx hy
  have same : Δ ⊢[PRAAx] cell (replaceActionColumn A' C' (sh n) (sh v)) x y ≐
      cell (orbitCramerReplacementFrom (sh G) (sh P) (sh K) (sh d) (sh n) (sh w) j' (sh v)) x y := by
    refine .orE (eq_or_ne y (sh v)) ?_ ?_
    · have eq : (y ≐ sh v) :: Δ ⊢[PRAAx] y ≐ sh v := Prf.hyp0
      have a := left.wk.eqTrans (sel_one (eqb_of_eq eq))
      have b := right.wk.eqTrans (sel_one (eqb_of_eq eq))
      have col := entry_congr (.eqRefl cols) eq
      exact a.eqTrans (selected.wk.eqTrans ((entry_congr (.eqRefl (entry (sh P) (entry rows x))) col).eqTrans b.eqSymm))
    · have ne : neg (y ≐ sh v) :: Δ ⊢[PRAAx] neg (y ≐ sh v) := Prf.hyp0
      exact (left.wk.eqTrans (sel_zero (eqb_of_ne ne))).eqTrans (right.wk.eqTrans (sel_zero (eqb_of_ne ne))).eqSymm
  simpa only [Δ, A, C, P₁, P₂, A', C', rows, cols, j, j', q, sh, x, y, z, shiftThree, Syn.shift, rem,
    subst_replaceActionColumn, subst_orbitMinorTable, subst_orbitCramerReplacementFrom,
    subst_orbitMinorColumns, subst_entry] using congrAp2 remF (entry_congr same (.eqRefl z)) (.eqRefl (sh q))

private def transposedTerm (R U E G K d n w u v b : PTm k) : PTm k :=
  productCramerSummand R U E G K d n w u (entry (orbitMinorColumns K d n w) v) v b

ipra_subst transposedTerm [subst_productCramerSummand, subst_entry, subst_orbitMinorColumns]

/-- Parameters of the two original sums in the trace numerator. -/
def traceProductData (R U E G K d n w u : PTm k) : PTm k := pairVector 8 ![R,U,E,G,K,d,n,w,u]

ipra_subst traceProductData [pairVector, subst_pairT]

/-- A pair of indices of the literal trace numerator. The first index
selects a Cramer column and the second an inner matrix-product summand. -/
def traceProductBody : PTm 3 :=
  let x := var 2
  transposedTerm (pairVectorField 8 x 0) (pairVectorField 8 x 1) (pairVectorField 8 x 2)
    (pairVectorField 8 x 3) (pairVectorField 8 x 4) (pairVectorField 8 x 5) (pairVectorField 8 x 6)
    (pairVectorField 8 x 7) (pairVectorField 8 x 8) (var 0) (var 1)

theorem trace_product_body_at (R U E G K d n w u v b : PTm k) :
    Γ ⊢[PRAAx] inst3 traceProductBody v b (traceProductData R U E G K d n w u) ≐
      productCramerSummand R U E G K d n w u (entry (orbitMinorColumns K d n w) v) v b := by
  change Γ ⊢[PRAAx] inst3 traceProductBody v b (traceProductData R U E G K d n w u) ≐
    transposedTerm R U E G K d n w u v b
  simp only [traceProductBody, inst3, subst_transposedTerm, subst_pairVectorField, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have read (i : Fin 9) : Γ ⊢[PRAAx] pairVectorField 8 (traceProductData R U E G K d n w u) i ≐ ![R,U,E,G,K,d,n,w,u] i :=
    pairVectorField_eq 8 ![R,U,E,G,K,d,n,w,u] (.eqRefl _) i
  ipra_congr (transposedTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
    (var 6) (var 7) (var 8) (var 9) (var 10) : PTm 11)
    with [read 0, read 1, read 2, read 3, read 4, read 5, read 6, read 7, read 8, .eqRefl v, .eqRefl b]

private theorem trace_product_row_sum (R U E G K d n w u v N : PTm k) :
    let data := traceProductData R U E G K d n w u
    let j := entry (orbitMinorColumns K d n w) v
    Γ ⊢[PRAAx] inst2 (oB traceProductBody) v (pairT N data) ≐
      ap2 (sumF productCramerBody) N (productCramerData R U E G K d n w u j v) := by
  intro data j
  refine (oB_at traceProductBody v N data).eqTrans
    (sum_congr_bounded (rowB traceProductBody) productCramerBody (pairT v data)
      (productCramerData R U E G K d n w u j v) N (.allI (.impI ?_)))
  let sh := fun (a : PTm k) => Syn.shift a
  let b : PTm (k+1) := var 0
  let Δ := lt b (sh N) :: Γ.map Fm.shift
  let data' := traceProductData (sh R) (sh U) (sh E) (sh G) (sh K) (sh d) (sh n) (sh w) (sh u)
  let j' := entry (orbitMinorColumns (sh K) (sh d) (sh n) (sh w)) (sh v)
  have left : Δ ⊢[PRAAx] inst2 (rowB traceProductBody) b (pairT (sh v) data') ≐
      inst3 traceProductBody (sh v) b data' := by
    rw [inst2_rowB]
    exact congrInst3 traceProductBody (fst_pair (sh v) data') (.eqRefl b) (snd_pair (sh v) data')
  have term := trace_product_body_at (Γ := Δ) (sh R) (sh U) (sh E) (sh G) (sh K) (sh d) (sh n) (sh w)
    (sh u) (sh v) b
  have right := product_cramer_body_at (Γ := Δ) (sh R) (sh U) (sh E) (sh G) (sh K) (sh d) (sh n) (sh w)
    (sh u) j' (sh v) b
  simpa only [Δ, sh, b, data, data', j, j', Syn.shift, subst_traceProductData, subst_pairT, subst_productCramerData,
    subst_entry, subst_orbitMinorColumns] using left.eqTrans (term.eqTrans right.eqSymm)

/-- The selected trace numerator sums the exact replacement determinants
over all selected columns and all native inner indices. Exchange these
finite sums inside iPRA, so a single inner index can contract against the
same row of the selected source generators. -/
theorem orbit_trace_product_numerator_transposed (R U E G K d n w u : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus R)) (hl : Γ ⊢[PRAAx] lt zero (width R))
    (hs : Γ ⊢[PRAAx] le one (pw K d))
    (hcols : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift n) ⟶
      lt (entry (Syn.shift (orbitMinorColumns K d n w)) (var 0)) (Syn.shift u))) :
    let s := pw K d
    let P := residueMatrixProductDims R one E G s s u
    let A := orbitMinorTable G K d n w
    let C := orbitMinorTable P K d n w
    Γ ⊢[PRAAx] orbitTraceNumerator (modulus R) (productTable R one) (width R) U A C n zero ≐
      rem (ap2 (sumF (pB traceProductBody)) s (pairT n (traceProductData R U E G K d n w u))) (modulus R) := by
  intro s P A C
  let q := modulus R
  let D := width R
  let T := productTable R one
  let data := traceProductData R U E G K d n w u
  have expand := orbit_trace_numerator_as_residue_sum (oB traceProductBody) q T D U A C n zero (pairT s data)
    hq (.allI (.impI ?_))
  · exact expand.eqTrans (congrAp2 remF (fubini traceProductBody n s data) (.eqRefl q))
  · let sh := fun (a : PTm k) => Syn.shift a
    let v : PTm (k+1) := var 0
    let Δ := lt v (sh n) :: Γ.map Fm.shift
    let s' := pw (sh K) (sh d)
    let q' := modulus (sh R)
    let P' := residueMatrixProductDims (sh R) one (sh E) (sh G) s' s' (sh u)
    let A' := orbitMinorTable (sh G) (sh K) (sh d) (sh n) (sh w)
    let C' := orbitMinorTable P' (sh K) (sh d) (sh n) (sh w)
    let j := entry (orbitMinorColumns (sh K) (sh d) (sh n) (sh w)) v
    have hv : Δ ⊢[PRAAx] lt v (sh n) := Prf.hyp0
    have hj : Δ ⊢[PRAAx] lt j (sh u) := by
      simpa only [Δ, sh, j, v, Syn.shift, subst_orbitMinorColumns] using hcols.allOpen.wk.impE hv
    have hs' : Δ ⊢[PRAAx] le one s' := by
      simpa only [Δ, sh, s', Syn.shift, pw, subst_ap2] using (Order.shift_one_le hs).wk
    have pos : Δ ⊢[PRAAx] le one q' := by
      simpa only [Δ, sh, q', Syn.shift, modulus, subst_fstT] using (Order.shift_one_le hq).wk
    have live : Δ ⊢[PRAAx] lt zero (width (sh R)) := by
      simpa only [Δ, sh, Syn.shift, width, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_zero] using
        (Order.shift_lt hl).wk
    have selected := replacement_selected_product_at (sh R) (sh U) (sh G) P' (sh K) (sh d) (sh n)
      (sh w) v pos live
    have inner := orbit_cramer_matrix_product_expansion (sh R) (sh U) (sh E) (sh G) (sh K) (sh d)
      (sh n) (sh w) (sh u) j v s' pos live hs' hj hv
    have row := trace_product_row_sum (Γ := Δ) (sh R) (sh U) (sh E) (sh G) (sh K) (sh d) (sh n) (sh w) (sh u) v s'
    have actual := selected.eqTrans (inner.eqTrans (congrAp2 remF row.eqSymm (.eqRefl q')))
    have result := (rem_eq_of_eq_rem (Common.pos_of_one_le pos) actual)
    simpa only [Δ, sh, s, s', q, q', D, T, P, P', A, A', C, C', data, v, Syn.shift, rem, subst_pairT,
      subst_orbitMinorTable, subst_traceProductData, subst_residueMatrixProductDims, subst_productTable,
      modulus, width, subst_fstT, subst_sndT, pw, subst_ap2, ConciseIPRA.PTm.subst_zero,
      ConciseIPRA.PTm.subst_succ] using result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageTraceNumeratorContraction
