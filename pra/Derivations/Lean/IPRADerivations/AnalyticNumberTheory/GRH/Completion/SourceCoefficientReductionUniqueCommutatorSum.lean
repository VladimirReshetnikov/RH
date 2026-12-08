import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueDiagonalCell
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiMinor

/-!
# The commutator of the column-raising derivation and the column-lowering operator, as double sums

Notation as in `SourceCoefficientReductionUniqueMoveCells`: `efCell Y N b Rc τ k d a a'` and
`feCell Y N b Rc τ k d a' a` are the summands of the coefficients of degree `d` of `E (F Y)` and of
`F (E Y)`, for the raising derivation `E = Σ_a x_{a,k} ∂/∂x_{a,k+1}` and the lowering operator
`F = Σ_a x_{a,k+1} ∂/∂x_{a,k}` over the rows `a < q` of the colour `τ`.

`supportFree Y N b Rc τ k q` is the bounded formula: at every degree `e ≤ N` with a nonzero
coefficient of `Y`, for every row `r < q` of the colour `τ`, the digits of `e` at the labels
`pairT r k` and `pairT r (k + 1)` are below `b - 1`.

`commutator_sum`: at a positive radix, under `supportFree`, for every degree `d`

    Σ_{a < q} Σ_{a' < q} efCell … d a a' + colourDigits b Rc τ (k + 1) q d · Y[d]
      ≐ Σ_{a' < q} Σ_{a < q} feCell … d a' a + colourDigits b Rc τ k q d · Y[d],

where the double sums are `GaussianRationalFubini.rowFirst efBody q q D` and
`GaussianRationalFubini.columnFirst feBody q q D` on the data `D = loweringData Y N b Rc τ k d`, and
`colourDigits b Rc τ k q d = Σ_{a < q} eqb Rc[a] τ · dg b (pairT a k) d` is the multiplicity of the
variables of the colour `τ` and the column `k` in the degree `d`
(`SourceCoefficientReductionUniqueWeight`). This is the identity `[E, F] = H` with
`H = Σ_a (x_{a,k} ∂/∂x_{a,k} - x_{a,k+1} ∂/∂x_{a,k+1})`, at the coefficient of degree `d`, written
without subtraction. The statement is for arbitrary terms in an arbitrary context.

The proof compares the two double sums cell by cell: for `a ≠ a'` the cells are equal
(`cells_commute`), and the cells with `a = a'` differ by the contribution of the row `a` to `H`
(`diagonal_cells`).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueCommutatorSum

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qadd qmul subst_qzero canonical qmul_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision
  (qone qadd_congr qmul_congr qmul_zero_left qmul_zero_right)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra (qmul_commutative)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (delta)
open LeanProofs.IPRA.Analysis.GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (termsEqual multiplyBody multiply_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (sum_delta_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalFubini
  (rowBody row_entry row rowSumBody row_sum_at rowFirst columnFirst)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open SourceCoefficientReductionSemiEuler (sum_pair_add leftData rightData left_data_at right_data_at)
open SourceCoefficientReductionSemiMinor (constBody const_body_at)
open SourceCoefficientReductionSignedScalar (signed subst_signed signed_congr_parts signed_zero signed_sum)
open SourceCoefficientReductionUniqueDiagonalCell (diagonal_cells)
open SourceCoefficientReductionUniqueLowering (loweringData subst_loweringData)
open SourceCoefficientReductionUniqueMoveCells
  (shiftOf raiseTerm efCell subst_efCell feCell subst_feCell cells_commute)
open SourceCoefficientReductionUniqueWeight
  (digitTerm subst_digitTerm digitData subst_digitData digitBody digit_body_at colourDigits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "deltaBody" => GaussianRationalMatrixFiniteSums.deltaBody
local notation "deltaSum" => GaussianRationalMatrixFiniteSums.deltaSum

/-! ## The cell programs -/

/-- The seven components of the data `loweringData Y N b Rc τ k d`. -/
def fields (x : PTm n) : Fin 7 → PTm n := pairVectorField 6 x

@[simp] theorem subst_fields {l : ℕ} (σ : Fin n → PTm l) (x : PTm n) (j : Fin 7) :
    Syn.subst σ (fields x j) = fields (Syn.subst σ x) j :=
  subst_pairVectorField σ 6 x j

theorem field_at (Y N b Rc τ k d : PTm n) (j : Fin 7) :
    Γ ⊢[PRAAx] fields (loweringData Y N b Rc τ k d) j ≐ ![Y, N, b, Rc, τ, k, d] j :=
  pairVectorField_eq 6 ![Y, N, b, Rc, τ, k, d] (.eqRefl _) j

theorem ef_cell_congr {Y Y' N N' b b' Rc Rc' τ τ' k k' d d' a a₁ a' a₂ : PTm n} (hY : Γ ⊢[PRAAx] Y ≐ Y')
    (hN : Γ ⊢[PRAAx] N ≐ N') (hb : Γ ⊢[PRAAx] b ≐ b') (hR : Γ ⊢[PRAAx] Rc ≐ Rc') (hτ : Γ ⊢[PRAAx] τ ≐ τ')
    (hk : Γ ⊢[PRAAx] k ≐ k') (hd : Γ ⊢[PRAAx] d ≐ d') (ha : Γ ⊢[PRAAx] a ≐ a₁) (ha' : Γ ⊢[PRAAx] a' ≐ a₂) :
    Γ ⊢[PRAAx] efCell Y N b Rc τ k d a a' ≐ efCell Y' N' b' Rc' τ' k' d' a₁ a₂ := by
  ipra_congr (efCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [hY, hN, hb, hR, hτ, hk, hd, ha, ha'] using [subst_efCell]

theorem fe_cell_congr {Y Y' N N' b b' Rc Rc' τ τ' k k' d d' a a₁ a' a₂ : PTm n} (hY : Γ ⊢[PRAAx] Y ≐ Y')
    (hN : Γ ⊢[PRAAx] N ≐ N') (hb : Γ ⊢[PRAAx] b ≐ b') (hR : Γ ⊢[PRAAx] Rc ≐ Rc') (hτ : Γ ⊢[PRAAx] τ ≐ τ')
    (hk : Γ ⊢[PRAAx] k ≐ k') (hd : Γ ⊢[PRAAx] d ≐ d') (ha' : Γ ⊢[PRAAx] a' ≐ a₂) (ha : Γ ⊢[PRAAx] a ≐ a₁) :
    Γ ⊢[PRAAx] feCell Y N b Rc τ k d a' a ≐ feCell Y' N' b' Rc' τ' k' d' a₂ a₁ := by
  ipra_congr (feCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [hY, hN, hb, hR, hτ, hk, hd, ha', ha] using [subst_feCell]

/-- The cell program of `E (F Y)`: the first index is the row `a` of the raising derivation, the
second index is the row `a'` of the lowering operator. -/
def efBody : PTm 3 :=
  efCell (fields (var 2) 0) (fields (var 2) 1) (fields (var 2) 2) (fields (var 2) 3) (fields (var 2) 4)
    (fields (var 2) 5) (fields (var 2) 6) (var 0) (var 1)

/-- The cell program of `F (E Y)`, with the same order of the indices: the first index is the row
`a` of the raising derivation, the second index is the row `a'` of the lowering operator. -/
def feBody : PTm 3 :=
  feCell (fields (var 2) 0) (fields (var 2) 1) (fields (var 2) 2) (fields (var 2) 3) (fields (var 2) 4)
    (fields (var 2) 5) (fields (var 2) 6) (var 1) (var 0)

theorem ef_body_at (Y N b Rc τ k d a a' : PTm n) :
    Γ ⊢[PRAAx] inst3 efBody a a' (loweringData Y N b Rc τ k d) ≐ efCell Y N b Rc τ k d a a' := by
  simp only [efBody, inst3, subst_efCell, subst_fields, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact ef_cell_congr (field_at Y N b Rc τ k d 0) (field_at Y N b Rc τ k d 1) (field_at Y N b Rc τ k d 2)
    (field_at Y N b Rc τ k d 3) (field_at Y N b Rc τ k d 4) (field_at Y N b Rc τ k d 5)
    (field_at Y N b Rc τ k d 6) (.eqRefl a) (.eqRefl a')

theorem fe_body_at (Y N b Rc τ k d a a' : PTm n) :
    Γ ⊢[PRAAx] inst3 feBody a a' (loweringData Y N b Rc τ k d) ≐ feCell Y N b Rc τ k d a' a := by
  simp only [feBody, inst3, subst_feCell, subst_fields, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact fe_cell_congr (field_at Y N b Rc τ k d 0) (field_at Y N b Rc τ k d 1) (field_at Y N b Rc τ k d 2)
    (field_at Y N b Rc τ k d 3) (field_at Y N b Rc τ k d 4) (field_at Y N b Rc τ k d 5)
    (field_at Y N b Rc τ k d 6) (.eqRefl a') (.eqRefl a)

/-! ## The bound on the support -/

/-- For every row `r < q` of the colour `τ` the digits of `e` at the labels `pairT r k` and
`pairT r (k + 1)` are below `b - 1`. -/
def rowsFree (b Rc τ k q e : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift q) ⟶ entry (Syn.shift Rc) (var 0) ≐ Syn.shift τ ⟶
    (lt (succ (dg (Syn.shift b) (pairT (var 0) (Syn.shift k)) (Syn.shift e))) (Syn.shift b) ⋏
      lt (succ (dg (Syn.shift b) (pairT (var 0) (succ (Syn.shift k))) (Syn.shift e))) (Syn.shift b)))

/-- At every degree `e ≤ N` with a nonzero coefficient of `Y`, the digits at the labels of the
columns `k` and `k + 1` of the rows of the colour `τ` are below `b - 1`. -/
def supportFree (Y N b Rc τ k q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift N)) ⟶
    neg (exponentCoefficient (Syn.shift Y) (Syn.shift N) (var 0) ≐ qzero) ⟶
    rowsFree (Syn.shift b) (Syn.shift Rc) (Syn.shift τ) (Syn.shift k) (Syn.shift q) (var 0))

ipra_subst rowsFree [subst_up_shift', subst_lt, subst_entry, dg, pw, subst_ap2, subst_pairT,
  ConciseIPRA.PTm.subst_succ]
ipra_subst supportFree [subst_up_shift', subst_lt, subst_neg, subst_exponentCoefficient, subst_qzero,
  subst_rowsFree, ConciseIPRA.PTm.subst_succ]

theorem rows_free_at (b Rc τ k q e r : PTm n) (h : Γ ⊢[PRAAx] rowsFree b Rc τ k q e)
    (hr : Γ ⊢[PRAAx] lt r q) (hc : Γ ⊢[PRAAx] entry Rc r ≐ τ) :
    Γ ⊢[PRAAx] lt (succ (dg b (pairT r k) e)) b ⋏ lt (succ (dg b (pairT r (succ k)) e)) b := by
  ipra_elim h at r with [hr, hc] using [rowsFree, subst_lt, subst_entry, dg, pw, subst_ap2, subst_pairT,
    ConciseIPRA.PTm.subst_succ]

/-- Read the bound at a degree with a nonzero coefficient, for a row of the colour `τ`. -/
theorem support_free_at (Y N b Rc τ k q e r : PTm n) (h : Γ ⊢[PRAAx] supportFree Y N b Rc τ k q)
    (hr : Γ ⊢[PRAAx] lt r q) (hc : Γ ⊢[PRAAx] entry Rc r ≐ τ)
    (hx : Γ ⊢[PRAAx] neg (exponentCoefficient Y N e ≐ qzero)) :
    Γ ⊢[PRAAx] lt (succ (dg b (pairT r k) e)) b ⋏ lt (succ (dg b (pairT r (succ k)) e)) b := by
  have he : Γ ⊢[PRAAx] lt e (succ N) :=
    .orE (lt_or_le N e) (.botE _ (.impE hx.wk (exponent_outside Y N e Prf.hyp0)))
      (Order.lt_succ_of_le Prf.hyp0)
  have rows : Γ ⊢[PRAAx] rowsFree b Rc τ k q e := by
    ipra_elim h at e with [he, hx] using [supportFree, subst_neg, subst_exponentCoefficient, subst_qzero,
      subst_rowsFree, ConciseIPRA.PTm.subst_succ]
  exact rows_free_at b Rc τ k q e r rows hr hc

/-! ## One pair of rows -/

/-- The contribution of the row `a` to the weight: the code of `eqb Rc[a] τ · dg b (pairT a k) d`
times the coefficient of `Y` at `d`. -/
def weightCell (Y N b Rc τ k d a : PTm n) : PTm n :=
  qmul (signed (digitTerm b Rc τ k d a) zero) (exponentCoefficient Y N d)

ipra_subst weightCell [GaussianRationalHorner.subst_qmul, subst_signed, subst_digitTerm,
  subst_exponentCoefficient, ConciseIPRA.PTm.subst_zero]

theorem weight_cell_canonical (Y N b Rc τ k d a : PTm n) : Γ ⊢[PRAAx] canonical (weightCell Y N b Rc τ k d a) :=
  qmul_canonical _ _

section Pair

variable (Y N b Rc τ k q d a a' : PTm n)

private theorem ef_other_colour (h : Γ ⊢[PRAAx] neg (entry Rc a ≐ τ)) :
    Γ ⊢[PRAAx] efCell Y N b Rc τ k d a a' ≐ qzero :=
  (qmul_congr ((signed_congr_parts (eqb_of_ne h) (.eqRefl zero)).eqTrans signed_zero) (.eqRefl _)).eqTrans
    (qmul_zero_left _)

private theorem fe_other_colour (h : Γ ⊢[PRAAx] neg (entry Rc a ≐ τ)) :
    Γ ⊢[PRAAx] feCell Y N b Rc τ k d a' a ≐ qzero :=
  (qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _)
    ((qmul_congr ((signed_congr_parts (eqb_of_ne h) (.eqRefl zero)).eqTrans signed_zero) (.eqRefl _)).eqTrans
      (qmul_zero_left _))).eqTrans (qmul_zero_right _))).eqTrans (qmul_zero_right _)

/-- Two different rows: the cells are equal. -/
private theorem off_diagonal (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (free : Γ ⊢[PRAAx] supportFree Y N b Rc τ k q) (ha : Γ ⊢[PRAAx] lt a q)
    (hne : Γ ⊢[PRAAx] neg (a ≐ a')) :
    Γ ⊢[PRAAx] efCell Y N b Rc τ k d a a' ≐ feCell Y N b Rc τ k d a' a := by
  refine .orE (eq_or_ne (entry Rc a) τ) ?_
    ((ef_other_colour Y N b Rc τ k d a a' Prf.hyp0).eqTrans (fe_other_colour Y N b Rc τ k d a a' Prf.hyp0).eqSymm)
  have hc : (entry Rc a ≐ τ) :: Γ ⊢[PRAAx] entry Rc a ≐ τ := Prf.hyp0
  exact cells_commute Y N b Rc τ k d a a' hb.wk hne.wk
    (.impI (support_free_at Y N b Rc τ k q _ a free.wk.wk ha.wk.wk hc.wk Prf.hyp0).andE₁)
    (.impI (support_free_at Y N b Rc τ k q _ a free.wk.wk ha.wk.wk hc.wk Prf.hyp0).andE₁)

private theorem one_left (X : PTm n) (hX : Γ ⊢[PRAAx] canonical X) : Γ ⊢[PRAAx] qmul qone X ≐ X :=
  (GaussianRationalFiniteProduct.raw_one_left X).eqTrans (GaussianTranslatedNonconstant.recode_eq X hX)

/-- The two cells of a pair of rows `a`, `a'` with the correction of the diagonal. -/
theorem cell_pair (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (free : Γ ⊢[PRAAx] supportFree Y N b Rc τ k q)
    (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] qadd (efCell Y N b Rc τ k d a a') (qmul (delta a a') (weightCell Y N b Rc τ (succ k) d a)) ≐
      qadd (feCell Y N b Rc τ k d a' a) (qmul (delta a a') (weightCell Y N b Rc τ k d a)) := by
  refine .orE (eq_or_ne a a') ?_ ?_
  · have h : (a ≐ a') :: Γ ⊢[PRAAx] a ≐ a' := Prf.hyp0
    have unit (X : PTm n) (hX : (a ≐ a') :: Γ ⊢[PRAAx] canonical X) :
        (a ≐ a') :: Γ ⊢[PRAAx] qmul (delta a a') X ≐ X :=
      (qmul_congr (delta_equal a a' h) (.eqRefl X)).eqTrans (one_left X hX)
    have hb' : (a ≐ a') :: Γ ⊢[PRAAx] b ≐ succ (pred b) := hb.wk
    have diagonal := diagonal_cells Y N b Rc τ k d a hb'
      (.impI (.impI (support_free_at Y N b Rc τ k q d a free.wk.wk.wk ha.wk.wk.wk Prf.hyp1 Prf.hyp0)))
    exact (qadd_congr
        (ef_cell_congr (.eqRefl Y) (.eqRefl N) (.eqRefl b) (.eqRefl Rc) (.eqRefl τ) (.eqRefl k) (.eqRefl d)
          (.eqRefl a) h.eqSymm)
        (unit _ (weight_cell_canonical Y N b Rc τ (succ k) d a))).eqTrans
      (diagonal.eqTrans
        (qadd_congr
          (fe_cell_congr (.eqRefl Y) (.eqRefl N) (.eqRefl b) (.eqRefl Rc) (.eqRefl τ) (.eqRefl k) (.eqRefl d)
            h.eqSymm (.eqRefl a))
          (unit _ (weight_cell_canonical Y N b Rc τ k d a))).eqSymm)
  · have hne : neg (a ≐ a') :: Γ ⊢[PRAAx] neg (a ≐ a') := Prf.hyp0
    have none (X : PTm n) : neg (a ≐ a') :: Γ ⊢[PRAAx] qmul (delta a a') X ≐ qzero :=
      (qmul_congr (delta_unequal a a' hne) (.eqRefl X)).eqTrans (qmul_zero_left X)
    exact qadd_congr (off_diagonal Y N b Rc τ k q d a a' hb.wk free.wk ha.wk hne)
      ((none _).eqTrans (none _).eqSymm)

end Pair

/-! ## The sum over the second row -/

section Row

variable (Y N b Rc τ k q d a : PTm n)

private theorem ef_combined_at (a' u : PTm n) :
    Γ ⊢[PRAAx] qadd
        (inst2 (leftData (rowBody efBody)) a' (pairT (pairT a (loweringData Y N b Rc τ k d)) (pairT a u)))
        (inst2 (rightData (deltaBody constBody)) a'
          (pairT (pairT a (loweringData Y N b Rc τ k d)) (pairT a u))) ≐
      qadd (efCell Y N b Rc τ k d a a') (qmul (delta a a') u) := by
  have right := GaussianRationalMatrixFiniteSums.delta_body_at (Γ := Γ) constBody a a' u
  rw [const_body_at] at right
  exact qadd_congr
    ((left_data_at (rowBody efBody) _ _ a').eqTrans
      ((row_entry efBody a a' _).eqTrans (ef_body_at Y N b Rc τ k d a a')))
    ((right_data_at (deltaBody constBody) _ _ a').eqTrans right)

private theorem fe_combined_at (a' u : PTm n) :
    Γ ⊢[PRAAx] qadd
        (inst2 (leftData (rowBody feBody)) a' (pairT (pairT a (loweringData Y N b Rc τ k d)) (pairT a u)))
        (inst2 (rightData (deltaBody constBody)) a'
          (pairT (pairT a (loweringData Y N b Rc τ k d)) (pairT a u))) ≐
      qadd (feCell Y N b Rc τ k d a' a) (qmul (delta a a') u) := by
  have right := GaussianRationalMatrixFiniteSums.delta_body_at (Γ := Γ) constBody a a' u
  rw [const_body_at] at right
  exact qadd_congr
    ((left_data_at (rowBody feBody) _ _ a').eqTrans
      ((row_entry feBody a a' _).eqTrans (fe_body_at Y N b Rc τ k d a a')))
    ((right_data_at (deltaBody constBody) _ _ a').eqTrans right)

private theorem selected (u : PTm n) (ha : Γ ⊢[PRAAx] lt a q) (hu : Γ ⊢[PRAAx] canonical u) :
    Γ ⊢[PRAAx] deltaSum constBody q a u ≐ u := by
  have h := sum_delta_canonical (Γ := Γ) constBody q a u ha (by rw [const_body_at]; exact hu)
  rwa [const_body_at] at h

/-- The sums over the second row, with the contributions of the row `a` to the two weights. -/
theorem row_pair (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (free : Γ ⊢[PRAAx] supportFree Y N b Rc τ k q)
    (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] qadd (row efBody a q (loweringData Y N b Rc τ k d)) (weightCell Y N b Rc τ (succ k) d a) ≐
      qadd (row feBody a q (loweringData Y N b Rc τ k d)) (weightCell Y N b Rc τ k d a) := by
  have terms : Γ ⊢[PRAAx] termsEqual
      (GaussianRationalFiniteSum.addBody (leftData (rowBody efBody)) (rightData (deltaBody constBody)))
      (GaussianRationalFiniteSum.addBody (leftData (rowBody feBody)) (rightData (deltaBody constBody))) q
      (pairT (pairT a (loweringData Y N b Rc τ k d)) (pairT a (weightCell Y N b Rc τ (succ k) d a)))
      (pairT (pairT a (loweringData Y N b Rc τ k d)) (pairT a (weightCell Y N b Rc τ k d a))) := by
    unfold termsEqual
    ipra_enter [ha'] with [hb, free, ha] using [subst_supportFree, subst_lt, subst_pairT, subst_loweringData,
      subst_weightCell, ConciseIPRA.PTm.subst_succ, PTm.subst_pred]
    exact (ef_combined_at _ _ _ _ _ _ _ _ (var 0) _).eqTrans
      ((cell_pair _ _ _ _ _ _ _ _ _ (var 0) hb free ha).eqTrans (fe_combined_at _ _ _ _ _ _ _ _ (var 0) _).eqSymm)
  have left := sum_pair_add (Γ := Γ) (rowBody efBody) (deltaBody constBody) q
    (pairT a (loweringData Y N b Rc τ k d)) (pairT a (weightCell Y N b Rc τ (succ k) d a))
  have right := sum_pair_add (Γ := Γ) (rowBody feBody) (deltaBody constBody) q
    (pairT a (loweringData Y N b Rc τ k d)) (pairT a (weightCell Y N b Rc τ k d a))
  exact (qadd_congr (.eqRefl _)
      (selected q a _ ha (weight_cell_canonical Y N b Rc τ (succ k) d a)).eqSymm).eqTrans
    (left.eqTrans ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms).eqTrans
      (right.eqSymm.eqTrans (qadd_congr (.eqRefl _)
        (selected q a _ ha (weight_cell_canonical Y N b Rc τ k d a))))))

end Row

/-! ## The sum of the contributions to the weight -/

/-- The code of the summand of `colourDigits`, on the data `digitData b Rc τ k d`. -/
def scalarBody : PTm 2 := signed digitBody zero

theorem scalar_body_at (x a : PTm n) : inst2 scalarBody a x = signed (inst2 digitBody a x) zero := by
  simp only [scalarBody, inst2, subst_signed, ConciseIPRA.PTm.subst_zero]

section Weight

variable (Y N b Rc τ k q d : PTm n)

private theorem weight_term (a : PTm n) :
    Γ ⊢[PRAAx] inst2 (multiplyBody scalarBody) a (pairT (exponentCoefficient Y N d) (digitData b Rc τ k d)) ≐
      weightCell Y N b Rc τ k d a := by
  have read := multiply_body_at (Γ := Γ) scalarBody (exponentCoefficient Y N d) a (digitData b Rc τ k d)
  rw [scalar_body_at] at read
  exact read.eqTrans ((qmul_commutative _ _).eqTrans
    (qmul_congr (signed_congr_parts (digit_body_at b Rc τ k d a) (.eqRefl zero)) (.eqRefl _)))

/-- The sum of the contributions of the rows below `q` is the multiplicity times the coefficient. -/
theorem weight_sum :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (multiplyBody scalarBody) q
        (pairT (exponentCoefficient Y N d) (digitData b Rc τ k d)) ≐
      qmul (signed (colourDigits b Rc τ k q d) zero) (exponentCoefficient Y N d) := by
  have codes : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum scalarBody q (digitData b Rc τ k d) ≐
      signed (ap2 (sumF digitBody) q (digitData b Rc τ k d)) (ap2 (sumF (zero : PTm 2)) q (digitData b Rc τ k d)) := by
    refine signed_sum scalarBody digitBody (zero : PTm 2) q _ _ (.allI (.impI ?_))
    rw [scalar_body_at]
    exact signed_congr_parts (.eqRefl _) (by simp [inst2]; exact .eqRefl _)
  have none : Γ ⊢[PRAAx] ap2 (sumF (zero : PTm 2)) q (digitData b Rc τ k d) ≐ zero := by
    refine sum_zero_of_bounded _ _ _ (.allI (.impI ?_))
    simp [inst2]
    exact .eqRefl _
  exact (GaussianRationalFiniteSum.sum_multiply scalarBody _ q _).eqTrans
    ((qmul_commutative _ _).eqTrans
      (qmul_congr (codes.eqTrans (signed_congr_parts (.eqRefl _) none)) (.eqRefl _)))

end Weight

/-! ## The double sums -/

section Total

variable (Y N b Rc τ k q d : PTm n)

private theorem ef_total_at (a : PTm n) :
    Γ ⊢[PRAAx] qadd
        (inst2 (leftData (rowSumBody efBody)) a
          (pairT (pairT q (loweringData Y N b Rc τ k d))
            (pairT (exponentCoefficient Y N d) (digitData b Rc τ (succ k) d))))
        (inst2 (rightData (multiplyBody scalarBody)) a
          (pairT (pairT q (loweringData Y N b Rc τ k d))
            (pairT (exponentCoefficient Y N d) (digitData b Rc τ (succ k) d)))) ≐
      qadd (row efBody a q (loweringData Y N b Rc τ k d)) (weightCell Y N b Rc τ (succ k) d a) := by
  exact qadd_congr ((left_data_at (rowSumBody efBody) _ _ a).eqTrans (row_sum_at efBody a q _))
    ((right_data_at (multiplyBody scalarBody) _ _ a).eqTrans (weight_term Y N b Rc τ (succ k) d a))

private theorem fe_total_at (a : PTm n) :
    Γ ⊢[PRAAx] qadd
        (inst2 (leftData (rowSumBody feBody)) a
          (pairT (pairT q (loweringData Y N b Rc τ k d))
            (pairT (exponentCoefficient Y N d) (digitData b Rc τ k d))))
        (inst2 (rightData (multiplyBody scalarBody)) a
          (pairT (pairT q (loweringData Y N b Rc τ k d))
            (pairT (exponentCoefficient Y N d) (digitData b Rc τ k d)))) ≐
      qadd (row feBody a q (loweringData Y N b Rc τ k d)) (weightCell Y N b Rc τ k d a) := by
  exact qadd_congr ((left_data_at (rowSumBody feBody) _ _ a).eqTrans (row_sum_at feBody a q _))
    ((right_data_at (multiplyBody scalarBody) _ _ a).eqTrans (weight_term Y N b Rc τ k d a))

/-- The commutator identity for the double sums of the cells, at the degree `d`:
`E F Y + λ_{k+1}(d) · Y = F E Y + λ_k(d) · Y`, where `λ_j(d)` is the multiplicity
`colourDigits b Rc τ j q d` of the variables of the colour `τ` and the column `j` in `d`. -/
theorem commutator_sum (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (free : Γ ⊢[PRAAx] supportFree Y N b Rc τ k q) :
    Γ ⊢[PRAAx] qadd (rowFirst efBody q q (loweringData Y N b Rc τ k d))
        (qmul (signed (colourDigits b Rc τ (succ k) q d) zero) (exponentCoefficient Y N d)) ≐
      qadd (columnFirst feBody q q (loweringData Y N b Rc τ k d))
        (qmul (signed (colourDigits b Rc τ k q d) zero) (exponentCoefficient Y N d)) := by
  have terms : Γ ⊢[PRAAx] termsEqual
      (GaussianRationalFiniteSum.addBody (leftData (rowSumBody efBody)) (rightData (multiplyBody scalarBody)))
      (GaussianRationalFiniteSum.addBody (leftData (rowSumBody feBody)) (rightData (multiplyBody scalarBody))) q
      (pairT (pairT q (loweringData Y N b Rc τ k d))
        (pairT (exponentCoefficient Y N d) (digitData b Rc τ (succ k) d)))
      (pairT (pairT q (loweringData Y N b Rc τ k d))
        (pairT (exponentCoefficient Y N d) (digitData b Rc τ k d))) := by
    unfold termsEqual
    ipra_enter [ha] with [hb, free] using [subst_supportFree, subst_lt, subst_pairT, subst_loweringData,
      subst_digitData, subst_exponentCoefficient, ConciseIPRA.PTm.subst_succ, PTm.subst_pred]
    exact (ef_total_at _ _ _ _ _ _ _ _ (var 0)).eqTrans
      ((row_pair _ _ _ _ _ _ _ _ (var 0) hb free ha).eqTrans (fe_total_at _ _ _ _ _ _ _ _ (var 0)).eqSymm)
  have left := sum_pair_add (Γ := Γ) (rowSumBody efBody) (multiplyBody scalarBody) q
    (pairT q (loweringData Y N b Rc τ k d)) (pairT (exponentCoefficient Y N d) (digitData b Rc τ (succ k) d))
  have right := sum_pair_add (Γ := Γ) (rowSumBody feBody) (multiplyBody scalarBody) q
    (pairT q (loweringData Y N b Rc τ k d)) (pairT (exponentCoefficient Y N d) (digitData b Rc τ k d))
  exact (qadd_congr (.eqRefl _) (weight_sum Y N b Rc τ (succ k) q d).eqSymm).eqTrans
    (left.eqTrans ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms).eqTrans
      (right.eqSymm.eqTrans (qadd_congr (GaussianRationalFubini.fubini feBody q q _) (weight_sum Y N b Rc τ k q d)))))

end Total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueCommutatorSum
