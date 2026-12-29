import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnChartPoint
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCellSamples

/-! # Testing a cell after collecting its sample weights

The test at a deep matrix code is independent of the sample
and its weight. The same test can select entries of both the
computed distribution and a proposed approximation. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 22300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open PackedRectangle (chartBit subst_chartBit cellMass subst_cellMass)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra (condVal subst_condVal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def chartTest (F G B : PTm 2) : PTm 2 :=
  let s := fstT (fstT (var 1))
  let t := sndT (fstT (var 1))
  let r := sndT (var 1)
  chartBit F G B (fstT (fstT s)) (sndT (fstT s)) (fstT (sndT s))
    (sndT (sndT s)) (fstT t) (fstT r) (fstT (sndT r)) (sndT (sndT r)) (var 0)

def cellTerms (F G B K W : PTm 2) : PTm 2 :=
  let args := sndT (var 1)
  let s := fstT (fstT args)
  let t := sndT (fstT args)
  let z := fstT (sndT (sndT (sndT args)))
  let amount := cellMass K W (fstT (fstT s)) (sndT (fstT s)) (fstT (sndT s)) z
    (fstT (var 1)) (fstT (sndT t)) (sndT (sndT t)) (var 0)
  condVal (inst2 (chartTest F G B) (var 0) args) amount scalarZero

theorem chartTest_at (F G B : PTm 2) (p a m L x y w X i r j : PTm n) :
    Γ ⊢[PRAAx] inst2 (chartTest F G B) j (chartArgs p a m L x y w X i r) ≐
      chartBit F G B p a m L x X i r j := by
  ipra_eval! [chartTest,chartArgs,splitArgs,subst_chartBit]

theorem cellTerms_at (F G B K W : PTm 2) (p a m L x N y w X i r j : PTm n) :
    Γ ⊢[PRAAx] inst2 (cellTerms F G B K W) j (pairT N (chartArgs p a m L x y w X i r)) ≐
      condVal (chartBit F G B p a m L x X i r j)
        (cellMass K W p a m (fstT r) N y w j) scalarZero := by
  ipra_eval! [cellTerms,chartArgs,splitArgs,subst_condVal,subst_cellMass,subst_inst2,subst_scalarZero]

#print axioms chartTest_at
#print axioms cellTerms_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
