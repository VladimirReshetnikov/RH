import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnOrbitMatrix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnTransport

/-! # Translation of the columns of the orbit matrix

Both the lifted inverse and right multiplication by the transpose
of the regular action read the same column. The complementary
coordinates and copy number stay fixed throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth multiplicativeAction commutingTest)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalEq rationalEq_congr)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalIndependentColumns (column_mul)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (colVec colVec_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2}
  {q p d f j r t b i w l a h U m y x : PTm n}

theorem orbitMatrix.move (c Z : PTm n) (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw q (signatureDepth a d h)) d m y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw q (signatureDepth a d h)) d m y U)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) (hw : Γ ⊢[PRAAx] lt w (Tuple.total q d one))
    (hb : Γ ⊢[PRAAx] lt b l) :
    let H := orbitMatrix A q p d f j a h c U m y l Z
    let k := l*Simultaneous.total q p d f
    let v := tupleMul q d (tupleInv q d i) w
    Γ ⊢[PRAAx] matEq
      (colVec (matMul (inst2 A (slotLift q d a h i) y) H m m k) m (slotColumn q p d f j r t b w))
      (colVec H m (slotColumn q p d f j r t b v)) m one := by
  have hq := hf.andE₁
  have hv := tupleMul_lt_modular hq (tupleInv_lt hq hi) hw
  have start := orbitMatrix.column A a h c U m y Z hq hp hj hr ht hw hb
  have finish := orbitMatrix.column A a h c U m y Z hq hp hj hr ht hv hb
  have e := slotOrbit.move c hf act comm hi hw
  exact ipra_chain matEq_trans [
    matEq_symm (column_mul _ _ _ _ _ _ (slotColumn_lt hq hp hj hr ht hw hb)),
    matMul_congr_right _ _ _ _ start,matEq_symm (matMul_assoc _ _ _ _ _ _ _),
    matMul_congr_left _ _ _ _ e,matEq_symm finish]

theorem orbitMatrix.agree (c Z : PTm n) (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw q (signatureDepth a d h)) d m y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw q (signatureDepth a d h)) d m y U)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) (hw : Γ ⊢[PRAAx] lt w (Tuple.total q d one))
    (hb : Γ ⊢[PRAAx] lt b l) (hx : Γ ⊢[PRAAx] lt x m) :
    let H := orbitMatrix A q p d f j a h c U m y l Z
    let k := l*Simultaneous.total q p d f
    let v := slotColumn q p d f j r t b w
    let L := fixedAction q p d f j zero zero l i
    Γ ⊢[PRAAx] rationalEq (cell (matMul (inst2 A (slotLift q d a h i) y) H m m k) x v)
      (cell (matMul H (transpose L k k) m k k) x v) := by
  intro H k v L
  have e := matEq_at (orbitMatrix.move c Z hf hp hj act comm hr ht hi hw hb) hx (le_refl one)
  exact rationalEq_trans (rationalEq_congr (colVec_at _ m _ x hx) (colVec_at _ m _ x hx) e)
    (rationalEq_symm (slotTranspose_at H hf.andE₁ hp hj hr ht hi hw hb hx))

#print axioms orbitMatrix.move
#print axioms orbitMatrix.agree

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
