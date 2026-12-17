import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowLookup
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct

/-! # Matrices that subtract two selected rows after zero padding -/

set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalRowLookup

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq)
open RationalBlockMatrices (vcatMat subst_vcatMat)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_vcat_left matEq_vcatMat matMul_zero_left)
open RationalDeterminantPrimeIntegral (integerRow)
open RationalDivision (subtract rationalEq_trans rationalEq_of_eq rationalEq_subtract_congr)
open RationalIntegralBlocks (integerRect subst_integerRect integer_at integer_vcat integer_identity
  integer_zero integer_add integer_neg)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_at matMul_sub_left)
open RationalSupMetric (subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G h s i j m k r : PTm n}

def valid (F r m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ lt (entry (Syn.shift F) (var 0)) (Syn.shift m))

def pad (X h s k : PTm n) := vcatMat X (zeroMat s k) h s k

def pick (F h s r : PTm n) := rows F (pad (identityMat h) h s h) r h

def difference (F G h s r : PTm n) := matSub (pick F h s r) (pick G h s r) r h

ipra_subst valid [Syn.subst_shift,Syn.shift_subst,subst_entry]
ipra_subst pad [subst_vcatMat,subst_zeroMat]
ipra_subst pick [subst_rows,subst_pad,subst_identityMat]
ipra_subst difference [subst_matSub,subst_pick]

theorem valid_at (ok : Γ ⊢[PRAAx] valid F r m) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] lt (entry F i) m := by
  ipra_elim ok at i with [hi] using [valid,subst_entry]

theorem integer_rows {A : PTm n} (ok : Γ ⊢[PRAAx] valid F r m)
    (int : Γ ⊢[PRAAx] integerRect A m k) :
    Γ ⊢[PRAAx] integerRect (rows F A r k) r k := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] with [ok,int] using [subst_cell,subst_denominatorOf,subst_rows,
    subst_valid,subst_integerRect]
  ipra_scope [_,_] sh _
  ipra_rw [rows_at (sh F) (sh A) hi hj] using [subst_denominatorOf]
  exact integer_at int (valid_at ok hi) hj

theorem integer_difference (left : Γ ⊢[PRAAx] valid F r (h+s))
    (right : Γ ⊢[PRAAx] valid G r (h+s)) :
    Γ ⊢[PRAAx] integerRect (difference F G h s r) r h := by
  have base := integer_vcat (integer_identity (Γ := Γ) h) (integer_zero s h)
  exact integer_add (integer_rows left base) (integer_neg (integer_rows right base))

theorem pick_at (X h s : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j k)
    (ok : Γ ⊢[PRAAx] lt (entry F i) (h+s)) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (pick F h s r) X r h k) i j)
      (cell (pad X h s k) (entry F i) j) := by
  have insert := matEq_trans (matMul_vcat_left (Γ := Γ) (identityMat h) (zeroMat s h) X h s h k)
    (matEq_vcatMat (matMul_id_left X h k) (matMul_zero_left s h k X))
  exact rationalEq_trans (product_at F _ X h hi ok hj) (matEq_at insert ok hj)

theorem difference_at (X h s : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j k)
    (left : Γ ⊢[PRAAx] lt (entry F i) (h+s)) (right : Γ ⊢[PRAAx] lt (entry G i) (h+s)) :
    let Y := pad X h s k
    Γ ⊢[PRAAx] rationalEq (cell (matMul (difference F G h s r) X r h k) i j)
      (subtract (cell Y (entry F i) j) (cell Y (entry G i) j)) := by
  intro Y
  exact rationalEq_trans (matEq_at (matMul_sub_left _ _ _ _ _ _) hi hj)
    (rationalEq_trans (rationalEq_of_eq (matSub_at _ _ _ _ _ _ hi hj))
      (rationalEq_subtract_congr (pick_at X h s hi hj left) (pick_at X h s hi hj right)))

#print axioms integer_difference
#print axioms difference_at

end LeanProofs.IPRA.Analysis.RationalRowLookup
