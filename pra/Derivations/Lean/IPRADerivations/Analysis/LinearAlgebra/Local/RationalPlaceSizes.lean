import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitSize
import IPRADerivations.Core.QuaternaryTerms

/-! # Comparing integral units with scaled evaluations at a finite family of places -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalStarAlgebraTraceForm (algMul)

/-- A common scale Q for the evaluations, lower and upper comparison
constants R and U, and a bound η for the error in multiplication. -/
structure PlaceSizes where
  read : PTm 4
  Q : PTm 1
  R : PTm 1
  U : PTm 1
  η : PTm 1

def PlaceSizes.atCell (f : PlaceSizes) (i j v : PTm 1) := inst4 f.read i j v (var 0)

/-- Each evaluation is bounded above by height. At least one evaluation
also bounds height from below. The product estimates are two-sided. -/
structure PlaceComparison (M : PRAModel) (x : M.V) (p : OrderProgram) (n q : PTm 1)
    (f : PlaceSizes) : Prop where
  scale : le one f.Q ∈ theory M x
  lower : le one f.R ∈ theory M x
  upper : le one f.U ∈ theory M x
  small : ∀ {v i j}, UnitColumn M x p v → lt i n ∈ theory M x → lt j q ∈ theory M x →
    le (f.atCell i j v) (f.U * unitSize p.d p.D v) ∈ theory M x
  large : ∀ {v}, UnitColumn M x p v →
    ∃ i j, lt i n ∈ theory M x ∧ lt j q ∈ theory M x ∧
      le (f.R * unitSize p.d p.D v) (f.atCell i j v) ∈ theory M x
  product : ∀ {v w i j}, UnitColumn M x p v → UnitColumn M x p w →
    lt i n ∈ theory M x → lt j q ∈ theory M x →
    le (f.Q * f.atCell i j (algMul p.E p.d v w))
      (two * f.atCell i j v * f.atCell i j w + f.η * unitSize p.d p.D v * unitSize p.d p.D w)
      ∈ theory M x
  factors : ∀ {v w i j}, UnitColumn M x p v → UnitColumn M x p w →
    lt i n ∈ theory M x → lt j q ∈ theory M x →
    le (f.atCell i j v * f.atCell i j w)
      (two * f.Q * f.atCell i j (algMul p.E p.d v w) + f.η * unitSize p.d p.D v * unitSize p.d p.D w)
      ∈ theory M x

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {n q : PTm 1} {f : PlaceSizes}
variable {i j k l v w : PTm 1}

theorem PlaceSizes.congr (f : PlaceSizes) (v : PTm 1)
    (ei : (i ≐ k) ∈ theory M x) (ej : (j ≐ l) ∈ theory M x) :
    (f.atCell i j v ≐ f.atCell k l v) ∈ theory M x :=
  ipra_fact [ei,ej] => congrInst4 f.read ei ej (.eqRefl v) (.eqRefl (var 0))

#print axioms PlaceSizes.congr

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
