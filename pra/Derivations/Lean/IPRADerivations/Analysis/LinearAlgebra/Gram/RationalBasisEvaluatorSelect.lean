import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorColumn
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluator
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerExtension

/-! # Selection commutes with extension by an identity matrix -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq)
open RationalKroneckerProduct (matKron subst_matKron matKron_read matKron_congr_matEq matMul_matKron
  kron_quo_lt lt_factor_right)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol blockMetric subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h j m r A B : PTm n}

private theorem unit_at {i k : PTm n} (Q : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] rationalEq (cell (matKron Q (identityMat one) r m one one) i k) (cell Q i k) := by
  have z : Γ ⊢[PRAAx] lt zero one := le_refl one
  have read := matKron_read Q (identityMat one) r m one one i zero k zero hi z hk z
  have e := (cell_congr (.eqRefl (matKron Q (identityMat one) r m one one))
    (show Γ ⊢[PRAAx] i ≐ one*i+zero by ipra_ring) (show Γ ⊢[PRAAx] k ≐ one*k+zero by ipra_ring)).eqTrans read
  have unit := identityMat_diag one zero zero z z (.eqRefl zero)
  exact rationalEq_trans (rationalEq_of_eq (e.eqTrans
    (RationalAlgebra.multiply_congr (.eqRefl _) unit)))
    (rationalEq_trans (rationalEq_of_eq (RationalDivision.multiply_one_right _))
      (RationalDivision.rationalEq_recode _))

theorem tensor_product (Q r m h e : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (matKron Q (identityMat h) r m h h) (matKron (identityMat m) e m m h one) (r*h) (m*h) m)
      (matMul (matKron (identityMat r) e r r h one) Q (r*h) r m) (r*h) m := by
  have left := matEq_trans (matMul_matKron (Γ := Γ) Q (identityMat h) (identityMat m) e r m m h h one)
    (matKron_congr_matEq (matMul_id_right Q r m) (matMul_id_left e h one))
  have right := matEq_trans (matMul_matKron (Γ := Γ) (identityMat r) e Q (identityMat one) r r m h one one)
    (matKron_congr_matEq (matMul_id_left Q r m) (matMul_id_right e h one))
  have eq := matEq_trans left (matEq_symm right)
  have hm : Γ ⊢[PRAAx] m*one ≐ m := by ipra_ring
  have hr : Γ ⊢[PRAAx] r*one ≐ r := by ipra_ring
  ipra_rw [hm,hr] at eq using [subst_matEq,subst_matMul]
  refine matEq_trans eq (matMul_congr_right _ (r*h) r m ?_)
  unfold matEq matEqRow
  ipra_enter [hi,hk] using [subst_cell,subst_rationalEq,subst_matKron,subst_identityMat]
  exact unit_at _ hi hk

theorem pick_product (Q r m h j : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (matKron Q (identityMat h) r m h h) (pick m h j) (r*h) (m*h) m)
      (matMul (pick r h j) Q (r*h) r m) (r*h) m :=
  tensor_product Q r m h (stdCol h j)

theorem evaluator_pick (E u : PTm n) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (matMul (evaluator E u h) (pick (u*h) h j) (u*h) ((u*h)*h) (u*h))
      (blockMetric (entry E j) u h) (u*h) (u*h) := by
  unfold matEq matEqRow
  ipra_enter [hi,hk] with [hj] using [subst_cell,subst_rationalEq,subst_matMul,subst_pick,
    subst_evaluator,subst_entry,subst_blockMetric]
  exact rationalEq_trans (pick_read _ hi hk hj)
    (rationalEq_of_eq (evaluator_read _ _ _ _ _ _ hi hk hj))

def onPicks (A B r m h : PTm n) := Fm.all (lt (var 0) (Syn.shift h) ⟶
  let P := pick (Syn.shift m) (Syn.shift h) (var 0)
  matEq (matMul (Syn.shift A) P (Syn.shift r) (Syn.shift m*Syn.shift h) (Syn.shift m))
    (matMul (Syn.shift B) P (Syn.shift r) (Syn.shift m*Syn.shift h) (Syn.shift m)) (Syn.shift r) (Syn.shift m))

ipra_subst onPicks [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matMul,subst_pick]

private theorem at_pick (eq : Γ ⊢[PRAAx] onPicks A B r m h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (matMul A (pick m h j) r (m*h) m) (matMul B (pick m h j) r (m*h) m) r m := by
  ipra_elim eq at j with [hj] using [onPicks,subst_matEq,subst_matMul,subst_pick]

theorem of_picks (eq : Γ ⊢[PRAAx] onPicks A B r m h) :
    Γ ⊢[PRAAx] matEq A B r (m*h) := by
  unfold matEq matEqRow
  ipra_enter [hi,hc] with [eq] using [subst_cell,subst_rationalEq,subst_onPicks]
  have qr := div_mod_at (x := var 0) (lt_factor_right hc)
  have hk := kron_quo_lt hc
  have read := matEq_at (at_pick eq qr.andE₂) hi hk
  have e := rationalEq_trans (rationalEq_symm (pick_read _ hi hk qr.andE₂))
    (rationalEq_trans read (pick_read _ hi hk qr.andE₂))
  exact rationalEq_congr (cell_congr (.eqRefl _) (.eqRefl _) qr.andE₁.eqSymm)
    (cell_congr (.eqRefl _) (.eqRefl _) qr.andE₁.eqSymm) e

#print axioms pick_product
#print axioms evaluator_pick
#print axioms of_picks

end LeanProofs.IPRA.Analysis.RationalSplitColumn
