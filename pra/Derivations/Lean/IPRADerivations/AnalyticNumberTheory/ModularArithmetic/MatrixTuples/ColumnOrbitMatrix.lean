import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotDecode
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotOrbit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic

/-! # A rectangular map assembled from marked orbits

Use one column of the seed matrix per copy and complementary
index. The zero marked coordinate selects that column. At every
other marked index apply the corresponding tested orbit matrix
to the same seed. -/

set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 18800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalDivision (rationalEq_of_eq)
open RationalArgmin (subst_rationalEq)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (colVec subst_colVec colVec_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f j r t b w l m x k : PTm n}

def orbitValue (A : PTm 2) (q p d f j a h c U m y Z x k : PTm n) :=
  let w := slotRead q p d f j k
  let v := colVec Z m (slotSeed q p d f j k)
  cell (matMul (slotOrbit A q d a h c U m y w) v m m one) x zero

ipra_subst orbitValue [subst_slotRead,subst_slotSeed,subst_cell,subst_matMul,subst_slotOrbit,subst_colVec]

def orbitArgs (q p d f j a h c U m y Z : PTm n) :=
  pairT (pairT (pairT q p) (pairT d f))
    (pairT (pairT (pairT j a) (pairT h c)) (pairT (pairT U m) (pairT y Z)))

ipra_subst orbitArgs [subst_pairT]

private def orbitBody (A : PTm 2) : PTm 3 :=
  let g := fstT (var 2)
  let u := fstT (sndT (var 2))
  let v := sndT (sndT (var 2))
  orbitValue A (fstT (fstT g)) (sndT (fstT g)) (fstT (sndT g)) (sndT (sndT g))
    (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (fstT (fstT v)) (sndT (fstT v)) (fstT (sndT v)) (sndT (sndT v)) (var 0) (var 1)

def orbitMatrix (A : PTm 2) (q p d f j a h c U m y l Z : PTm n) :=
  GaussianRationalFiberVandermonde.table (orbitBody A) m (l*Simultaneous.total q p d f) (orbitArgs q p d f j a h c U m y Z)

ipra_subst orbitMatrix [GaussianRationalFiberVandermonde.subst_table,Simultaneous.subst_total,subst_orbitArgs]

theorem orbitMatrix.atIndex (A : PTm 2) (j a h c U y Z : PTm n)
    (hx : Γ ⊢[PRAAx] lt x m) (hk : Γ ⊢[PRAAx] lt k (l*Simultaneous.total q p d f)) :
    Γ ⊢[PRAAx] cell (orbitMatrix A q p d f j a h c U m y l Z) x k ≐
      orbitValue A q p d f j a h c U m y Z x k := by
  ipra_table hx hk [orbitBody,orbitArgs,subst_orbitValue]

private theorem orbitValue.eval (A : PTm 2) (a h c U m y Z x : PTm n)
    (read : Γ ⊢[PRAAx] slotRead q p d f j k ≐ w)
    (seed : Γ ⊢[PRAAx] slotSeed q p d f j k ≐ b) :
    Γ ⊢[PRAAx] orbitValue A q p d f j a h c U m y Z x k ≐
      cell (matMul (slotOrbit A q d a h c U m y w) (colVec Z m b) m m one) x zero := by
  dsimp only [orbitValue]
  ipra_rw [read,seed] using [subst_cell,subst_matMul,subst_slotOrbit,subst_colVec]

theorem orbitMatrix.column (A : PTm 2) (a h c U m y Z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hw : Γ ⊢[PRAAx] lt w (Tuple.total q d one)) (hb : Γ ⊢[PRAAx] lt b l) :
    Γ ⊢[PRAAx] matEq
      (colVec (orbitMatrix A q p d f j a h c U m y l Z) m (slotColumn q p d f j r t b w))
      (matMul (slotOrbit A q d a h c U m y w)
        (colVec Z m (slotColumn q p d f j r t b zero)) m m one) m one := by
  have hv := slotColumn_lt hq hp hj hr ht hw hb
  have read := slotRead_at b hq hp hj hr ht hw
  have seed := slotSeed_at b hq hp hj hr ht hw
  unfold matEq matEqRow
  ipra_enter [hx,hz] with [hv,read,seed] using [subst_colVec,subst_orbitMatrix,subst_slotColumn,
    subst_slotOrbit,subst_matMul,subst_slotRead,subst_slotSeed,Simultaneous.subst_total,
    subst_rationalEq,subst_cell]
  ipra_scope [x,z] _ _ shifting [j,a,h,c,U,m,y,Z]
  have row := orbitMatrix.atIndex A j' a' h' c' U' y' Z' hx hv
  have ev := orbitValue.eval A a' h' c' U' m' y' Z' x read seed
  ipra_rw [Order.eq_zero_of_lt_one hz] using [subst_cell,subst_rationalEq]
  exact rationalEq_of_eq ((colVec_at _ m' _ x hx).eqTrans (row.eqTrans ev))

#print axioms orbitMatrix.atIndex
#print axioms orbitMatrix.column

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
