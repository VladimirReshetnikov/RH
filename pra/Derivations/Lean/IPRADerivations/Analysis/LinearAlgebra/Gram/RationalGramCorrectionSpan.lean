import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramCorrection

/-! # The Gram correction belongs to the span of the original columns

Pack the coefficients used in the individual representatives.
The resulting factorization holds independently of any residue test. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing.GramFamily

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat matMul_zero_left)
open RationalColumnList (pack subst_pack read product)
open RationalCosetCode (witness subst_witness)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (colVec_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N x y i j : PTm n}

def coefficientList (F : GramFamily) : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  witness (inst1 F.family.matrix x) (inst1 F.width x) (inst2 F.points (var 0) x) (inst2 F.points (var 0) y)

def coefficients (F : GramFamily) (N x y : PTm n) :=
  pack F.coefficientList (inst1 F.width x) N (pairT x y)

ipra_subst coefficients [subst_pack,subst_inst1]

theorem coefficient_at (F : GramFamily) (j x y : PTm n) :
    Γ ⊢[PRAAx] inst2 F.correctionList j (pairT x y) ≐
      matMul (inst1 F.columns x) (inst2 F.coefficientList j (pairT x y))
        (inst1 F.ambient x) (inst1 F.width x) one := by
  refine (computed F j x y).eqTrans ?_
  unfold representative
  rw [← matrix_at F x]
  apply Prf.eqSymm
  rw [inst2]
  simp [coefficientList,subst_inst2,subst_witness,subst_inst1]
  ipra_rw [fst_pair x y,snd_pair x y] using [subst_witness,subst_inst1,subst_inst2,subst_matMul]

private theorem span_at (F : GramFamily) (y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (inst1 F.ambient x)) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (F.correction N x y) i j)
      (cell (matMul (inst1 F.columns x) (F.coefficients N x y)
        (inst1 F.ambient x) (inst1 F.width x) N) i j) := by
  have col := product F.coefficientList (inst1 F.columns x) (inst1 F.ambient x)
    (inst1 F.width x) (pairT x y) hj
  have eq := matEq_trans (matEq_of_eq (M := inst1 F.ambient x) (N := one) (coefficient_at F j x y))
    (matEq_symm col)
  refine rationalEq_trans (rationalEq_of_eq (read F.correctionList (pairT x y) hi hj)) ?_
  exact rationalEq_trans (matEq_at eq hi (le_refl one)) (rationalEq_of_eq (colVec_at _ _ _ _ hi))

theorem span (F : GramFamily) (N x y : PTm n) :
    Γ ⊢[PRAAx] matEq (F.correction N x y) (matMul (inst1 F.columns x) (F.coefficients N x y)
      (inst1 F.ambient x) (inst1 F.width x) N) (inst1 F.ambient x) N := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_cell,subst_rationalEq,subst_inst1,subst_matMul,
    subst_correction,subst_coefficients]
  exact span_at F _ hi hj

theorem perpendicular {F : GramFamily} {N x y T t : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul T (inst1 F.columns x) t (inst1 F.ambient x) (inst1 F.width x))
      (zeroMat t (inst1 F.width x)) t (inst1 F.width x)) :
    Γ ⊢[PRAAx] matEq (matMul T (F.correction N x y) t (inst1 F.ambient x) N) (zeroMat t N) t N := by
  let b := inst1 F.ambient x
  let p := inst1 F.width x
  let C := F.coefficients N x y
  refine matEq_trans (matMul_congr_right T t b N (span F N x y))
    (matEq_trans (matEq_symm (matMul_assoc T _ C t b p N)) ?_)
  exact matEq_trans (matMul_congr_left C t p N h) (matMul_zero_left t p N C)

#print axioms span
#print axioms perpendicular

end LeanProofs.IPRA.Analysis.RationalMetricPairing.GramFamily
