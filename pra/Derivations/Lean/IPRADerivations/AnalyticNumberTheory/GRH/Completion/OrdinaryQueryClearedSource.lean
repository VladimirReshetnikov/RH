import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSourceScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryShortColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexScaledReadout

/-! # Clear the unnormalized Gaussian source of an ordinary query

Construct the partners and local maps from the cell shape. Compensate
the input multiplier in the projection, so the normalized Gaussian
matrix is unchanged in value. The determinant still measures the
unnormalized columns. -/

set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianMatrixEnergy (realified)
open GaussianRationalSyntheticBounds (natCode)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalArithmetic (multiply)
open RationalDivision (reciprocal)
open RationalMatrixAlgebra (matEq)
open RationalPrimeValuation (nonzero)
open RationalProjectedEnergy.Regular (Span)
open SpreadColumnBasis (unitClasses unitFactors)
open SpreadRamifiedIndex (sourceIndex interior LocalLift places_at lifts_large)
open TerminalGainArchCofinal (level)

variable (u : GaussianWitness) (r : Request)

def clearing :=
  let e := querySpan r u.data.projection.span
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let o := TerminalGainCofinalSource.data S cutoffCoordinate t u.data.M (level S cutoffCoordinate t D)
  let h := u.data.src
  LocalLift.readoutScale h.shape h.rows h.cell h.size o.placeCount
    (interior S cutoffCoordinate t D) h.classes (u.s*two) (natCode e.N) (realified u.W e.N u.s) (e.N*two)

def clearedWith (c : PTm 1) : GaussianWitness :=
  let a := u.data
  let e := querySpan r a.projection.span
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let o := TerminalGainCofinalSource.data S cutoffCoordinate t a.M (level S cutoffCoordinate t D)
  let h := a.src
  let src := { h with Y := unitClasses h.shape h.rows h.classes
                      X := unitFactors h.size o.placeCount h.classes }
  let lift := LocalLift.fromReadout (sourceIndex o) h.shape h.rows h.cell h.size o.placeCount
    h.classes (u.s*two)
  let p := { a.projection with scale := multiply a.projection.scale (reciprocal c) }
  { u with W := Span.normalizedSource c u.W e.N u.s
           data := { a with src := src, projection := p, lift := lift } }

def cleared := u.clearedWith r (u.clearing r)

theorem clearing_nonzero {Γ : List (Fm PTm 1)} :
    Γ ⊢[PRAAx] nonzero (u.clearing r) := by
  dsimp only [clearing]
  exact LocalLift.readout_scale_nonzero _ _ _ _ _ _ _ _ _ _ _

theorem normalized_cleared {Γ : List (Fm PTm 1)} :
    let e := querySpan r u.data.projection.span
    Γ ⊢[PRAAx] matEq (realified ((u.cleared r).generated r).W e.N u.s)
      (realified (u.generated r).W e.N u.s) (e.N*two) (u.s*two) := by
  intro e
  exact Span.realified_compensate u.data.projection.scale u.W e.N u.s (u.clearing_nonzero r)

/-- Read the cell data before generating the orbit and changing the lift.
This presentation also avoids comparing two generated spans by reduction. -/
def inputShape :=
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let a := u.data.src
  let f := (TerminalGainCofinalSource.data S cutoffCoordinate t u.data.M (level S cutoffCoordinate t D)).placeCount
  let z := interior S cutoffCoordinate t D
  lt a.cell (TerminalSourceFamilyTable.tableSize a.shape) ⋏
    le one (Foundations.SequenceComposition.length (TerminalSourceFamilyTable.familyAt a.shape a.rows a.cell)) ⋏
    le one a.size ⋏ le one a.height ⋏
    (u.s*two ≐ SpreadColumnBasis.sumWidth a.shape a.rows a.cell (pw (succ z) f * a.classes)) ⋏
    le a.rows (f*a.size) ⋏ SpreadColumnBasis.boxesByColour a.shape a.cell f a.box

theorem raw_formula :
    u.rawSource r =
      (let e := querySpan r u.data.projection.span
       let S := r.movingInputs
       let t := movingOrder r.tailOrder
       let D := fieldDiscriminant S
       let h := u.data.src
       let o := TerminalGainCofinalSource.data S cutoffCoordinate t u.data.M (level S cutoffCoordinate t D)
       let f := o.placeCount
       let z := interior S cutoffCoordinate t D
       le one u.data.M ⋏ le one u.data.frame.power ⋏ le one (u.s*two) ⋏
         u.inputShape r ⋏
         u.data.lift.rawTests (sourceIndex o) h.shape h.rows h.cell h.Y h.X h.size f
           (SpreadColumnBasis.sourceBase h.size f h.height) z h.classes (natCode e.N)
           (realified u.W e.N u.s) (e.N*two) (u.s*two)) := rfl

theorem raw_of_lift (c : PTm 1)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.sourceShape r)
    (power : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one u.data.frame.power)
    (lift : let e := querySpan r u.data.projection.span
            let S := r.movingInputs
            let t := movingOrder r.tailOrder
            let D := fieldDiscriminant S
            let a := u.data.src
            let o := TerminalGainCofinalSource.data S cutoffCoordinate t u.data.M (level S cutoffCoordinate t D)
            let f := o.placeCount
            let z := interior S cutoffCoordinate t D
            let I := sourceIndex o
            let X := Span.normalizedSource c u.W e.N u.s
            let Γ := [r.supplyGuard r.tailOrder]
            (Γ ⊢[PRAAx] le one (I.steps*I.b)) →
            (Γ ⊢[PRAAx] SpreadColumnBasis.sourceConditions a.shape a.rows a.cell a.size f a.height
              a.box z a.classes (u.s*two)) →
            (Γ ⊢[PRAAx] (LocalLift.fromReadout I a.shape a.rows a.cell a.size f a.classes (u.s*two)).rawTests
              I a.shape a.rows a.cell (unitClasses a.shape a.rows a.classes)
              (unitFactors a.size f a.classes) a.size f (SpreadColumnBasis.sourceBase a.size f a.height)
              z a.classes (natCode e.N) (realified X e.N u.s) (e.N*two) (u.s*two))) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.clearedWith r c).rawSource r := by
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let w := (projected r ((u.generated r).weighted.model r)).orbit
  let o := TerminalGainCofinalSource.data S cutoffCoordinate t u.data.M (level S cutoffCoordinate t D)
  dsimp only [sourceShape] at h
  ipra_rcases h as ⟨hm,width,shape⟩
  have large := r.supply_large r.tailOrder
  have src := r.supply_sources r.tailOrder
  have hf := places_at S cutoffCoordinate t u.data.M (level S cutoffCoordinate t D)
    src.andE₁ src.andE₂ large
  have cond := w.conditions_of_shape S t D hf.andE₁ shape
  have steps : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one ((sourceIndex o).steps*(sourceIndex o).b) :=
    Common.one_le_mul _ _ (le_trans (Common.one_le_succ (num 9)) (lifts_large S cutoffCoordinate t large))
      (le_trans hf.andE₁ hf.andE₂)
  have raw := lift steps cond
  have shape' : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.inputShape r := shape
  rw [raw_formula]
  have hm' : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one u.data.M := hm
  have hw : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one (u.s*two) := width
  exact .andI hm' (.andI power (.andI hw (.andI shape' raw)))

theorem raw_of_shape
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.sourceShape r)
    (power : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one u.data.frame.power) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.cleared r).rawSource r := by
  apply u.raw_of_lift r _ h power
  intro e S t D a o f z I X Γ steps cond
  exact LocalLift.raw_of_scaled I (b := natCode e.N)
    (Z := realified u.W e.N u.s) (m := e.N*two) steps cond
    (Span.realified_normalized (u.clearing r) u.W e.N u.s)

theorem source_of_shape (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.sourceShape r)
    (power : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one u.data.frame.power) :
    let g := projected r (((u.cleared r).generated r).weighted.model r)
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] g.sourceTests r.movingInputs (movingOrder r.tailOrder)
      (fieldDiscriminant r.movingInputs) :=
  (u.cleared r).source_of_raw r hN (u.raw_of_shape r h power)

#print axioms clearing_nonzero
#print axioms normalized_cleared
#print axioms raw_of_lift
#print axioms raw_of_shape
#print axioms source_of_shape

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
