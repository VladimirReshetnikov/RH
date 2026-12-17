import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceRealization
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelPlaceCount

/-! # Trace order data at the ordinary place count -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open PairedDiscriminants (TraceProgram TraceDiagram PairRow)
open RationalMetricGraph.TraceOrder
open PrimeRemainderAdmissibleRanks (fieldExponent placePeriodExponent)
open PrimeRemainderAdmissibleConductor (conductor)
open FinalLevelPlaceCount (fullCount)
open SpreadNeighborOrdinaryConductor (tower_conductor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def binaryIndex (x : PTm n) := succ (succ (fieldExponent x))
def ternaryIndex (x : PTm n) := succ (placePeriodExponent (fieldExponent x))
def levelTables (x : PTm n) := tables (binaryIndex x) (ternaryIndex x)
def levelUnit (x : PTm n) := unitColumn (binaryIndex x) (ternaryIndex x)

theorem level_conductor (x : PTm n) :
    Γ ⊢[PRAAx] SpreadNeighborOrdinaryConductor.conductor (succ (binaryIndex x)) (ternaryIndex x) ≐
      conductor (num 18480) x :=
  (tower_conductor (fieldExponent x) (placePeriodExponent (fieldExponent x))).eqSymm

theorem level_dimension (x : PTm n) :
    Γ ⊢[PRAAx] (levelTables x).dim ≐ two * fullCount (num 18480) x := by
  refine (dimension (binaryIndex x) (ternaryIndex x)).eqTrans (congrMul (.eqRefl _) ?_)
  unfold fullCount
  ipra_congr (phi (var 0) : PTm 1) with [level_conductor x] using [phi]

theorem level_sizes (x : PTm n) :
    let A := levelTables x
    let q := conductor (num 18480) x
    Γ ⊢[PRAAx] (A.rows ≐ num 3 * q) ⋏ (two * A.scale ≐ num 9239 * q) := by
  have eq := level_conductor (Γ := Γ) x
  exact .andI ((frame_rows _ _).eqTrans (congrMul (.eqRefl _) eq))
    ((scale _ _).eqTrans (congrMul (.eqRefl _) eq))

theorem level_order_at (x : PTm n) {f : PTm n}
    (count : Γ ⊢[PRAAx] f ≐ fullCount (num 18480) x) :
    let A := levelTables x
    Γ ⊢[PRAAx] TraceDiagram.orderAt A.E A.a A.C f A.frame A.rows A.scale (levelUnit x) := by
  have dim := (level_dimension x).eqTrans (congrMul (.eqRefl _) count.eqSymm)
  have field := tables_field (Γ := Γ) (binaryIndex x) (ternaryIndex x)
  change Γ ⊢[PRAAx] RationalBlockAlgebraDeterminant.isRatField (levelTables x).E
    (levelTables x).a (levelTables x).dim at field
  ipra_rw [dim] at field using [RationalBlockAlgebraDeterminant.subst_isRatField]
  exact .andI field (marked_at (marked_tables _ _) dim)

theorem level_order (x : PTm n) (prog : TraceProgram n) {f : PTm n}
    (count : Γ ⊢[PRAAx] f ≐ fullCount (num 18480) x) :
    let A := levelTables x
    Γ ⊢[PRAAx] (A.install prog).orderData f A.frame A.rows A.scale (levelUnit x) :=
  level_order_at x count

def diagram (x : PTm n) (d : TraceDiagram n) :=
  let A := levelTables x
  {d with E := A.E, a := A.a, C := A.C}

def witness (x : PTm n) (w : TraceDiagram.Witness n) :=
  let A := levelTables x
  {w with dualFrame := A.frame, dualRows := A.rows, dualScale := A.scale, imaginary := levelUnit x}

/-- The order clause of the lift geometry for either choice of row. -/
theorem row_order (x : PTm n) (d : TraceDiagram n) (mix : Bool) (r : PairRow n)
    (w : TraceDiagram.Witness n) (count : Γ ⊢[PRAAx] r.f ≐ fullCount (num 18480) x) :
    let p := (diagram x d).atRow mix r
    let z := witness x w
    Γ ⊢[PRAAx] p.orderData r.f z.dualFrame z.dualRows z.dualScale z.imaginary :=
  level_order x ((diagram x d).atRow mix r) count

#print axioms level_order_at
#print axioms row_order
#print axioms level_dimension
#print axioms level_sizes
#print axioms level_order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder
