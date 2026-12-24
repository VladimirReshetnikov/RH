import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitRead

/-! # A bounded word witnessing balanced membership -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory boxPairCode boxPairCode_lt boxPairLimit boxPair_read)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}
variable {w b : PTm 1} {H : PTm 2}

theorem BalancedOrbit.word (h : BalancedOrbit M x p S n q V v)
    (t : PeriodicAction M x p S n) (u : SeedUnits M x p V q) (a : UnitColumn M x p v)
    (bound : OrbitGapBound M x p S n q V H) :
    let b := succ (read H v)
    ∃ w, lt w (boxPairLimit n q b) ∈ theory M x ∧ OrbitRead M x p S n q V v b w := by
  intro b
  obtain ⟨A,B,e,small⟩ := h.compressed t u a bound
  have hb : (b ≐ succ (pred b)) ∈ theory M x := by
    ipra_derive []
    exact Common.pos_of_succ (a := b) (c := read H v) (.eqRefl _)
  refine ⟨boxPairCode A B n q b (var 0),?_,(orbitRead_iff t.source).mpr ?_⟩
  · exact ipra_fact [hb] => boxPairCode_lt A B n q (var 0) hb
  have f := boxPair_read (A := A) (B := B) (n := n) (q := q) hb small
  refine e.transport ?_ (fun i j hi hj => (f i j hi hj).1)
    (fun i j hi hj => (f i j hi hj).2) t.source
  intro j _
  ipra_derive []
  exact .eqRefl _

#print axioms BalancedOrbit.word

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
