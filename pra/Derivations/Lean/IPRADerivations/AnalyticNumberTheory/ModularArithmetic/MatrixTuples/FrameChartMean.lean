import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameChartSupport
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameChartTransport
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameLineShift
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalRowAverage

/-! # Averaging over a finite family of line charts

Changing the starting point along a nonzero vector transports the chart
by an invertible linear map. Thus all rows reached from a row agree with
it. Their common mass gives C² = (p^t−1)C and idempotence of the mean. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalIndependentColumns (idempotent)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g D E : PTm 2} {p t m y j k l Z : PTm n}

def chartChanges (g D E : PTm 2) (p t j y : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift p) (Syn.shift t)) ⟶ neg (var 0 ≐ zero) ⟶
    chartTransport g (Syn.shift p) (Syn.shift t) (pairT (Syn.shift j) (Syn.shift y))
      (pairT (inst2 g (var 0) (pairT (Syn.shift j) (Syn.shift y))) (Syn.shift y))
      (inst2 D (var 0) (pairT (Syn.shift j) (Syn.shift y)))
      (inst2 E (var 0) (pairT (Syn.shift j) (Syn.shift y))))

def lineCharts (g D E : PTm 2) (p t m y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    routesTo g (pw (Syn.shift p) (Syn.shift t)) (Syn.shift m) (pairT (var 0) (Syn.shift y)) ⋏
    chartChanges g D E (Syn.shift p) (Syn.shift t) (var 0) (Syn.shift y))

ipra_subst chartChanges [Syn.shift_subst,Syn.subst_shift,subst_chartTransport,subst_inst2]
ipra_subst lineCharts [Syn.shift_subst,Syn.subst_shift,subst_routesTo,subst_chartChanges]

theorem chartChanges_at (changes : Γ ⊢[PRAAx] chartChanges g D E p t j y)
    (hz : Γ ⊢[PRAAx] lt Z (pw p t)) (nz : Γ ⊢[PRAAx] neg (Z ≐ zero)) :
    Γ ⊢[PRAAx] chartTransport g p t (pairT j y) (pairT (inst2 g Z (pairT j y)) y)
      (inst2 D Z (pairT j y)) (inst2 E Z (pairT j y)) := by
  ipra_elim changes at Z with [hz,nz] using [chartChanges,subst_chartTransport,subst_inst2]

theorem lineCharts_at (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] routesTo g (pw p t) m (pairT j y) ⋏ chartChanges g D E p t j y := by
  ipra_elim charts at j with [hj] using [lineCharts,subst_routesTo,subst_chartChanges]

theorem chartCount_on_support (k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (changes : Γ ⊢[PRAAx] chartChanges g D E p t j y)
    (hit : Γ ⊢[PRAAx] neg (inst2 (chartRow g) l (chartData p t (pairT j y)) ≐ zero)) :
    Γ ⊢[PRAAx] chartCount g p t (pairT l y) k ≐ chartCount g p t (pairT j y) k := by
  have w := chartWitness_spec hit
  have e := chartTransport_count k hp (chartChanges_at changes w.andE₁ w.andE₂.andE₁)
  ipra_rw [w.andE₂.andE₂] at e using [subst_chartCount]
  exact e.eqSymm

theorem chartMatrix_constant (hp : Γ ⊢[PRAAx] le two p)
    (changes : Γ ⊢[PRAAx] chartChanges g D E p t j y) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] constantOnRow (chartRow g) (chartMatrix g p t m y) m k
      (chartData p t (pairT j y)) (chartCount g p t (pairT j y) k) := by
  unfold constantOnRow
  ipra_enter [hl,hit] with [hp,changes,hk] using [subst_chartChanges,subst_chartData,subst_chartMatrix,
    subst_chartCount,subst_cell,subst_natCode,subst_inst2]
  exact (chartMatrix_at _ _ _ _ hl hk).eqTrans (natCode_congr (chartCount_on_support _ hp changes hit))

theorem chartMatrix_square (hp : Γ ⊢[PRAAx] le two p) (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y) :
    let C := chartMatrix g p t m y
    Γ ⊢[PRAAx] matEq (matMul C C m m m) (scaleMat (natCode (pred (pw p t))) C m m) m m := by
  dsimp only
  unfold matEq matEqRow
  ipra_enter [hj,hk] with [hp,charts] using [subst_lineCharts,subst_chartMatrix,subst_scaleMat,subst_natCode,
    subst_matMul,subst_rationalEq,subst_cell]
  have q := lineCharts_at charts hj
  exact count_scale_cell hj hk (chartMatrix_at _ _ _ _ hj hk)
    (naturalRow_average hj hk (chartMatrix_row _ _ _ _ hj) (chart_mass hp q.andE₁)
      (chartMatrix_constant hp q.andE₂ hk))

theorem lineMean_idempotent (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] le two t)
    (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y) :
    Γ ⊢[PRAAx] idempotent (lineMean g p t m y) m :=
  idempotent_of_count_square (line_mass_pos hp ht) (chartMatrix_square hp charts)

#print axioms chartChanges_at
#print axioms lineCharts_at
#print axioms chartCount_on_support
#print axioms chartMatrix_constant
#print axioms chartMatrix_square
#print axioms lineMean_idempotent

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
