import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexColumnAddress
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisAllColumns

/-! # The source of the measured column before translation

For the unit input lists the candidate pool factors through the
whole list of scalar differences. This identifies the precise
column used by the greedy step without a change to a pivot basis. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 39000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalCyclicAction (product)
open RationalIndependentColumns (column_mul)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (colVec colVec_congr_matEq)
open SpreadColumnBasis (scalarMoves shortSource unitBasis unitClasses unitFactors)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)

theorem unit_pool {n : ℕ} {Γ : List (Fm PTm n)} (S q c k f z B P Z m s : PTm n) :
    Γ ⊢[PRAAx] matEq (pool S q c (unitClasses S q B) (unitFactors k f B) k f z B P Z m s)
      (matMul (matMul P Z m m s) (shortSource S q c k f z B s) m s s) m s := by
  let R := product (scalarMoves S q c z f B) s f
  let U := unitBasis S q c k f z B
  exact matEq_trans (matMul_congr_left U m s s (matEq_symm (matMul_assoc P Z R m m s s)))
    (matMul_assoc (matMul P Z m m s) R U m s s s)

namespace OrbitWitness

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D : PTm 1)

theorem selected_difference (j : PTm 1) (basic : Γ ⊢[PRAAx] w.basicData)
    (hj : Γ ⊢[PRAAx] lt j (w.selectedRank S t D)) :
    let a := w.src
    let b := w.maps
    let n := cutoffCoordinate
    let f := (data S n t w.M (level S n t D)).placeCount
    let z := interior S n t D
    let proj := matMul b.E b.F b.target b.target b.target
    let V := matMul proj b.Z b.target b.target b.width
    let g := w.translationIndex S t D j
    let p := inst2 (w.sourceSelector S t D) j (var 0)
    let Y := shortSource a.shape a.rows a.cell a.size f z a.classes b.width
    a.Y = unitClasses a.shape a.rows a.classes → a.X = unitFactors a.size f a.classes →
    (Γ ⊢[PRAAx] lt g b.order ⋏ lt p b.width ⋏
      matEq (colVec (w.selectedW S t D) b.rows j)
        (matMul b.measurement (matMul (inst2 b.translations g b.actionCode)
          (matMul V (colVec Y b.width p) b.target b.width one) b.target b.target one)
          b.rows b.target one) b.rows one) := by
  intro a b n f z proj V g p Y hy hx
  ipra_rcases w.selected_column S t D j basic hj as ⟨hg,hp,col⟩
  have factor : Γ ⊢[PRAAx] matEq (w.selectedPool S t D) (matMul V Y b.target b.width b.width)
      b.target b.width := by
    dsimp only [selectedPool]
    rw [show w.src.Y = _ from hy,show w.src.X = _ from hx]
    exact unit_pool a.shape a.rows a.cell a.size f z a.classes proj b.Z b.target b.width
  have eq := matEq_trans (colVec_congr_matEq factor hp)
    (matEq_symm (column_mul V Y b.target b.width b.width p hp))
  exact .andI hg (.andI hp (matEq_trans col (matMul_congr_right b.measurement b.rows b.target one
    (matMul_congr_right (inst2 b.translations g b.actionCode) b.target b.target one eq))))

#print axioms selected_difference

end OrbitWitness

#print axioms unit_pool

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
