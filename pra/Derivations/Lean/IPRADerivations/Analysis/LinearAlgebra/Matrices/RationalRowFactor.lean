import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowDescent

/-! # Factor a reduced row map through the full coordinate space -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalRowLookup

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockMatrices (subMat_at)
open RationalDivision (subtract subtract_congr rationalEq_trans rationalEq_of_eq rationalEq_subtract_congr)
open RationalLocalDefect (matMul_subMat_rows)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matMul_sub_left matSub_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F R h s i j k : PTm n}

def selection (F r k : PTm n) := rows F (identityMat k) r k

ipra_subst selection [subst_rows,subst_identityMat]

theorem selected_at (X : PTm n) {m : PTm n}
    (hi : Γ ⊢[PRAAx] lt i h) (fit : Γ ⊢[PRAAx] lt (entry F i) m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (selection F h m) X h m k) i j)
      (cell X (entry F i) j) :=
  rationalEq_trans (product_at _ _ _ _ hi fit hj) (matEq_at (matMul_id_left X m k) fit hj)

theorem coordinate_product (A X : PTm n) (rep : Γ ⊢[PRAAx] representatives R h s)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    let B := matMul A X (h+s) (h+s) k
    Γ ⊢[PRAAx] rationalEq (cell (matMul (coordinates R A h (h+s)) X h (h+s) k) i j)
      (subtract (cell B i j) (cell B (entry R i) j)) := by
  intro B
  have ext := lt_of_lt_of_le hi (le_add_right h s)
  have fit := (representative rep ext).andE₂.andE₁
  have bound : Γ ⊢[PRAAx] le (zero+h) (h+s) := le_congr (zero_add h).eqSymm (.eqRefl _) (le_add_right h s)
  have top := matMul_subMat_rows A X zero h (h+s) (h+s) k bound
  refine rationalEq_trans (matEq_at (matMul_sub_left _ _ _ _ _ _) hi hj)
    (rationalEq_trans (rationalEq_of_eq (matSub_at _ _ _ _ _ _ hi hj)) ?_)
  exact rationalEq_subtract_congr
    (rationalEq_trans (matEq_at top hi hj) (rationalEq_of_eq ((subMat_at B _ _ _ _ _ _ hi hj).eqTrans
      (cell_congr (.eqRefl _) (zero_add _) (zero_add _)))))
    (product_at R A X _ hi fit hj)

theorem induced_factor_at (rep : Γ ⊢[PRAAx] representatives R h s)
    (ok : Γ ⊢[PRAAx] valid F (h+s) (h+s)) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    let A := coordinates R (selection F (h+s) (h+s)) h (h+s)
    let B := pad (identityMat h) h s h
    Γ ⊢[PRAAx] rationalEq (cell (matMul A B h (h+s) h) i j) (cell (induced F R h s) i j) := by
  intro A B
  have ext := lt_of_lt_of_le hi (le_add_right h s)
  have fit := (representative rep ext).andE₂.andE₁
  refine rationalEq_trans (coordinate_product _ B rep hi hj) (rationalEq_trans
    (rationalEq_subtract_congr (selected_at B ext (valid_at ok ext) hj)
      (selected_at B fit (valid_at ok fit) hj)) (rationalEq_of_eq ?_))
  have right := (rows_at (through F R h) B hi hj).eqTrans
    (cell_congr (.eqRefl _) (through_at F R hi) (.eqRefl _))
  exact ((matSub_at _ _ _ _ _ _ hi hj).eqTrans (subtract_congr (rows_at F B hi hj) right)).eqSymm

theorem induced_factor (rep : Γ ⊢[PRAAx] representatives R h s)
    (ok : Γ ⊢[PRAAx] valid F (h+s) (h+s)) :
    let A := coordinates R (selection F (h+s) (h+s)) h (h+s)
    let B := pad (identityMat h) h s h
    Γ ⊢[PRAAx] matEq (matMul A B h (h+s) h) (induced F R h s) h h := by
  dsimp only
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [rep,ok] using [subst_rationalEq,subst_cell,subst_matMul,subst_coordinates,
    subst_selection,subst_pad,subst_identityMat,subst_induced,subst_representatives,subst_valid]
  exact induced_factor_at rep ok hi hj

#print axioms selected_at
#print axioms induced_factor

end LeanProofs.IPRA.Analysis.RationalRowLookup
