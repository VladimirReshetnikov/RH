import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialDot
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGraphSlices
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalConstantMatrix
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics

/-! # Evaluate a polynomial matrix after a constant right change

The prefix of the matrix product grows by one scaled polynomial at a
time. Its declared width stays fixed, including at inner dimension zero.
The evaluation argument may be an arbitrary Gaussian rational. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalCoefficientScaling (scaled scaled_length scaled_lookup evaluation_linearity)
open GaussianRationalHorner (evaluate hornerF horner_congr_entries qzero qadd qmul)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_dot_zero scalar_dot_succ subst_scalarDot)
open GaussianRationalPolynomialBuffers (added added_length added_lookup added_evaluation
  zeros zeros_length zeros_lookup zeros_evaluation)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianScalarDeterminant (evaluatedTable)
open RationalConstantMatrix (padded evaluated_at)
open RationalGaussianEmbedding (embed embed_congr)
open RationalMatrixAlgebra (matMul_cell_embedding scalar_dot_congr_cells)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length coefficient_lookup)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embeddedTable)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h k t i d u : PTm n}

export RationalPolynomialDot (value subst_value)

private theorem entries (P C d z : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (eq : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ d)) ⟶
      entry (Syn.shift (coefficients P (succ d))) (var 0) ≐ entry (Syn.shift C) (var 0))) :
    Γ ⊢[PRAAx] value P d z ≐ evaluate C z :=
  (congrAp3 hornerF (coefficients_length _ _) (.eqRefl _) (.eqRefl _)).eqTrans
    ((horner_congr_entries _ _ _ _ _ eq (le_refl _)).eqTrans
      (congrAp3 hornerF hC.eqSymm (.eqRefl _) (.eqRefl _)))

private theorem slice_cell (A u : PTm n) {r : PTm n}
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] cell (matrix (slice A h r u) h r) t i ≐ embed (entry (cell A t i) u) :=
  (matrix_lookup _ _ _ _ _ ht hi).eqTrans (embed_congr (slice_at A u ht hi))

private theorem read_coefficient (A B r : PTm n)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i k) (hu : Γ ⊢[PRAAx] lt u (succ d)) :
    Γ ⊢[PRAAx] entry (coefficients (cell (changeTable A B h r k d) t i) (succ d)) u ≐
      scalarDot (matrix (slice A h r u) h r) (matrix B r k) r t i :=
  (coefficient_lookup _ _ _ hu).eqTrans ((embed_congr (changeTable_at _ _ _ ht hi hu)).eqTrans
    (matMul_cell_embedding _ _ _ _ _ _ _ ht hi))

private theorem restrict_dot (A B r u : PTm n) (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] scalarDot (matrix (slice A h (succ r) u) h (succ r)) (matrix B (succ r) k) r t i ≐
      scalarDot (matrix (slice A h r u) h r) (matrix B r k) r t i := by
  refine scalar_dot_congr_cells _ _ _ _ _ _ _ ?_ ?_
  · ipra_enter [hj] with [ht]
    exact (slice_cell _ _ ht (lt_of_lt_of_le hj (le_succ_self _))).eqTrans (slice_cell _ _ ht hj).eqSymm
  · ipra_enter [hj] with [hi]
    exact (matrix_lookup _ _ _ _ _ (lt_of_lt_of_le hj (le_succ_self _)) hi).eqTrans
      (matrix_lookup _ _ _ _ _ hj hi).eqSymm

theorem value_zero (A B d z : PTm n) (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] value (cell (changeTable A B h zero k d) t i) d z ≐ qzero := by
  refine (entries _ (zeros (succ d)) _ _ (zeros_length _) ?_).eqTrans (zeros_evaluation _ _)
  ipra_enter [hu] with [ht,hi]
  exact (read_coefficient _ _ _ ht hi hu).eqTrans
    ((scalar_dot_zero _ _ _ _).eqTrans (zeros_lookup _ _ hu).eqSymm)

theorem value_succ (A B r d z : PTm n) (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] value (cell (changeTable A B h (succ r) k d) t i) d z ≐
      qadd (value (cell (changeTable A B h r k d) t i) d z)
        (qmul (value (cell A t r) d z) (embed (cell B r i))) := by
  let C := coefficients (cell (changeTable A B h r k d) t i) (succ d)
  let D := coefficients (cell A t r) (succ d)
  let b := embed (cell B r i)
  have len := coefficients_length (Γ := Γ) (cell A t r) (succ d)
  refine (entries _ (added C (scaled D b) (succ d)) _ _ (added_length _ _ _) ?_).eqTrans
    ((added_evaluation _ _ _ _ (coefficients_length _ _) ((scaled_length _ _).eqTrans len)).eqTrans
      (qadd_congr (.eqRefl _) ((evaluation_linearity _ _ _).eqTrans (qmul_commutative _ _))))
  ipra_enter [hu] with [ht,hi,len] using [C,D,b]
  ipra_scope u sh Δ shifting [A,B,r]
  have jr := le_refl (Γ := Δ) (succ r')
  have x := (slice_cell A' u ht jr).eqTrans (coefficient_lookup _ _ _ hu).eqSymm
  have y := matrix_lookup B' _ _ _ _ jr hi
  have old := (restrict_dot A' B' r' u ht hi).eqTrans (read_coefficient _ _ _ ht hi hu).eqSymm
  refine (read_coefficient _ _ _ ht hi hu).eqTrans ((scalar_dot_succ _ _ _ _ _).eqTrans ?_)
  exact (qadd_congr old ((qmul_congr x y).eqTrans ((qmul_commutative _ _).eqTrans
    (scaled_lookup _ _ _ (lt_congr (.eqRefl _) len.eqSymm hu)).eqSymm))).eqTrans
      (added_lookup _ _ _ _ hu).eqSymm

theorem change_evaluation (A B h r k d z t i X Y : PTm n)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i k)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      (cell (Syn.shift X) (Syn.shift t) (var 0) ≐
        value (cell (Syn.shift A) (Syn.shift t) (var 0)) (Syn.shift d) (Syn.shift z) ⋏
       cell (Syn.shift Y) (var 0) (Syn.shift i) ≐ embed (cell (Syn.shift B) (var 0) (Syn.shift i))))) :
    Γ ⊢[PRAAx] value (cell (changeTable A B h r k d) t i) d z ≐ scalarDot X Y r t i := by
  ipra_induct_upto r
  · exact (value_zero _ _ _ _ ht hi).eqTrans (scalar_dot_zero _ _ _ _).eqSymm
  · ipra_step [ih,hj] with [ht,hi] using [subst_value,subst_cell,subst_changeTable,subst_scalarDot]
    have row := rows.allOpen.wk.wk.impE hj
    exact (value_succ _ _ _ _ _ ht hi).eqTrans
      ((qadd_congr ih (qmul_congr row.andE₁.eqSymm row.andE₂.eqSymm)).eqTrans (scalar_dot_succ _ _ _ _ _).eqSymm)

/-- The same polynomial is the transposed dot product if the supplied
matrices store the entries in transposed positions. -/
theorem change_evaluation_transpose (A B h r k d z t i X Y : PTm n)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i k)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      (cell (Syn.shift X) (Syn.shift i) (var 0) ≐ embed (cell (Syn.shift B) (var 0) (Syn.shift i)) ⋏
       cell (Syn.shift Y) (var 0) (Syn.shift t) ≐
         value (cell (Syn.shift A) (Syn.shift t) (var 0)) (Syn.shift d) (Syn.shift z)))) :
    Γ ⊢[PRAAx] value (cell (changeTable A B h r k d) t i) d z ≐ scalarDot X Y r i t := by
  ipra_induct_upto r
  · exact (value_zero _ _ _ _ ht hi).eqTrans (scalar_dot_zero _ _ _ _).eqSymm
  · ipra_step [ih,hj] with [ht,hi] using [subst_value,subst_cell,subst_changeTable,subst_scalarDot]
    have row := rows.allOpen.wk.wk.impE hj
    exact (value_succ _ _ _ _ _ ht hi).eqTrans
      ((qadd_congr ih ((qmul_commutative _ _).eqTrans
        (qmul_congr row.andE₁.eqSymm row.andE₂.eqSymm))).eqTrans (scalar_dot_succ _ _ _ _ _).eqSymm)

/-- Supply just the evaluated row when the right factor is the constant
polynomial table of the same declared degree. -/
theorem padded_dot (A B h k d z t i X : PTm n)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i k)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift k) ⟶
      cell (Syn.shift X) (Syn.shift t) (var 0) ≐
        value (cell (Syn.shift A) (Syn.shift t) (var 0)) (Syn.shift d) (Syn.shift z))) :
    Γ ⊢[PRAAx] value (cell (changeTable A B h k k d) t i) d z ≐
      scalarDot X (evaluatedTable (embeddedTable (padded B k d) k d) k z) k t i := by
  refine change_evaluation _ _ _ _ _ _ _ _ _ _ _ ht hi ?_
  ipra_enter [hj] with [hi]
  exact .andI (rows.allOpen.wk.impE hj) (evaluated_at _ _ _ _ _ _ hj hi)

#print axioms change_evaluation_transpose
#print axioms padded_dot

end LeanProofs.IPRA.Analysis.RationalGraphColumns
