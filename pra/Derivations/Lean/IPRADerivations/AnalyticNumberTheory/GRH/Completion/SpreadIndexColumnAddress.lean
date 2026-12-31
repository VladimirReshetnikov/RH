import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyColumnSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

/-! # Recovering the source column of each selected translation

The orbit witness records a measured list of independent images.
Recover the translation and the original column from its actual
greedy run. The column selector is a binary program so that a lift
can use it at the output index and the common external input. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalGreedySubspaceSelection (greedy199Param greedyBlockIndex greedySourceIndex greedy_measured_column
  translateBlockBody subst_greedySourceIndex)
open RationalMatrixAlgebra (matEq matMul)
open RationalOrthogonalBasis (colVec)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D : PTm 1)

def selectedPool :=
  let b := w.maps
  let a := w.src
  let n := cutoffCoordinate
  let f := (data S n t w.M (level S n t D)).placeCount
  let proj := matMul b.E b.F b.target b.target b.target
  pool a.shape a.rows a.cell a.Y a.X a.size f (interior S n t D) a.classes proj b.Z b.target b.width

def selectionInputs :=
  let b := w.maps
  greedy199Param b.G zero (w.selectedPool S t D) b.target b.width b.actionCode

def translationIndex (j : PTm 1) :=
  let b := w.maps
  greedyBlockIndex (translateBlockBody b.translations) b.G b.order b.target b.width
    (w.selectionInputs S t D) (w.scheduledSteps S t D) j

def sourceSelector : PTm 2 :=
  let b := w.maps
  greedySourceIndex (translateBlockBody b.translations) (Syn.shift b.G) (Syn.shift b.order)
    (Syn.shift b.target) (Syn.shift b.width) (Syn.shift (w.selectionInputs S t D))
    (Syn.shift (w.scheduledSteps S t D)) (var 0)

theorem selected_column (j : PTm 1) (basic : Γ ⊢[PRAAx] w.basicData)
    (hj : Γ ⊢[PRAAx] lt j (w.selectedRank S t D)) :
    let b := w.maps
    let g := w.translationIndex S t D j
    let p := inst2 (w.sourceSelector S t D) j (var 0)
    Γ ⊢[PRAAx] lt g b.order ⋏ lt p b.width ⋏
      matEq (colVec (w.selectedW S t D) b.rows j)
        (matMul b.measurement (matMul (inst2 b.translations g b.actionCode)
          (colVec (w.selectedPool S t D) b.target p) b.target b.target one)
          b.rows b.target one) b.rows one := by
  intro b g p
  unfold basicData at basic
  ipra_rcases basic as ⟨_,_,sym,piv,hN,_⟩
  dsimp only [p,sourceSelector,inst2]
  simp only [subst_greedySourceIndex,subst_shift_unary,Syn.subst_var,Matrix.cons_val_zero]
  exact greedy_measured_column b.translations b.G zero (w.selectedPool S t D) b.measurement
    b.rows b.order b.target b.width b.actionCode (w.scheduledSteps S t D) j sym piv hN hj

#print axioms selected_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
