import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRotatedPeriodTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalExponentialRank

/-! # Column bounds from rotated determinants

Each column can choose its own dimensions, number of summands,
quadrature size, truncation, denominator and total weight bound.
The estimates are needed only at significant paired maxima. -/

set_option autoImplicit false
set_option maxHeartbeats 2850000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMatrixRotation

open_ipra

open GaussianRationalMetric (qnormSq squaredTolerance)
open GaussianRationalOrbitMoments (stable sample tag)
open GaussianRationalRelativeNormAlgebra (midpoint)
open RationalArgmin (rationalLE)
open RationalColumnPeak (pairedAt pairedTolerances pairedPeak pairedValue
  small_of_paired control_of_kernels)
open RationalInnerInverse (kernel)
open RationalMatrixAlgebra (smallEntries matEq_refl)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {J p k j Y h x H L T S B F : PTm n}

/-- Programs evaluated at a column index and the common input. -/
structure Columns where
  data : Data
  rule : Rule
  input : PTm 2
  terms : PTm 2
  rows : PTm 2
  extra : PTm 2
  denominator : PTm 2
  mass : PTm 2
  period : PTm 2
  factors : PTm 2
  sampleError : PTm 2
  rowError : PTm 2

def check (c : Columns) (J p k j Y h x H L T S B F : PTm n) :=
  let i := pairedPeak Y h j
  let y := pairedValue Y i j
  let atCol := fun f => inst2 f j x
  lt i h ⟶ rationalLE (squaredTolerance B T) (qnormSq y) ⟶
    columnData c.data c.rule J p k j Y h (atCol c.input) H L T S B F (atCol c.terms)
      (atCol c.rows) (atCol c.extra) (atCol c.denominator) (atCol c.mass)
      (atCol c.period) (atCol c.factors) (atCol c.sampleError) (atCol c.rowError)

def checks (c : Columns) (J p k Y h x H L T S B F : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ check c (Syn.shift J) (Syn.shift p)
    (Syn.shift k) (var 0) (Syn.shift Y) (Syn.shift h) (Syn.shift x) (Syn.shift H)
    (Syn.shift L) (Syn.shift T) (Syn.shift S) (Syn.shift B) (Syn.shift F))

ipra_subst check
ipra_subst checks [Syn.shift_subst,Syn.subst_shift]

theorem paired_of_rotations (c : Columns)
    (ht : Γ ⊢[PRAAx] le one T) (hl : Γ ⊢[PRAAx] le one L)
    (hj : Γ ⊢[PRAAx] lt j k) (hk : Γ ⊢[PRAAx] smallEntries (kernel J p k) k k H one)
    (room : Γ ⊢[PRAAx] le (succ F) (two*(two*S)*B))
    (budget : Γ ⊢[PRAAx] le (two*(two*(two*(two*(two*S))))) L)
    (row : Γ ⊢[PRAAx] check c J p k j Y h x H L T S B F) :
    Γ ⊢[PRAAx] pairedAt Y Y h j B T := by
  let atCol := fun f => inst2 f j x
  let w := c.rule
  let M := atCol c.rows
  let N := atCol c.terms
  let G := atCol c.mass
  let v := atCol c.input
  let s := setup c.data N M v G (L*T) (atCol c.extra)
  have hn : Γ ⊢[PRAAx] le one (turns c.data N M v G (L*T)) := GaussianBalancedRadiusSyntax.unit_positive _
  unfold pairedAt
  ipra_enter [hi] with [hn,ht,hl,hj,hk,room,budget,row]
  refine control_of_kernels (P := sample (familyCode c.data)) (A := stable w.fixed) (D := w.varying)
    (C := midpoint (stable w.fixed) w.varying) (g := w.change) (t := tag) (M := M) (x := s)
    hn ht hl budget ?_
  ipra_enter [high] with [hi,ht,hl,hj,hk,room,row]
  exact column_test c.data w N M _ _ G _ _ _ _ ht hl hj hk room high ((row.impE hi).impE high)

theorem small_of_rotations (c : Columns)
    (ht : Γ ⊢[PRAAx] le one T) (hl : Γ ⊢[PRAAx] le one L)
    (hk : Γ ⊢[PRAAx] smallEntries (kernel J p k) k k H one)
    (room : Γ ⊢[PRAAx] le (succ F) (two*(two*S)*B))
    (budget : Γ ⊢[PRAAx] le (two*(two*(two*(two*(two*S))))) L)
    (rows : Γ ⊢[PRAAx] checks c J p k Y h x H L T S B F) :
    Γ ⊢[PRAAx] smallEntries Y (h*two) k B T := by
  refine small_of_paired ht (matEq_refl _ _ _) ?_
  unfold pairedTolerances
  ipra_enter [hj] with [ht,hl,hk,room,budget]
  exact paired_of_rotations c ht hl hj hk room budget (rows.allOpen.wk.impE hj)

#print axioms paired_of_rotations
#print axioms small_of_rotations

end LeanProofs.IPRA.Analysis.GaussianMatrixRotation
