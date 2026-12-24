import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitMixedStep

/-! # A mixed product estimate over the whole exponent table -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory cutBox packedCut packedCut_total
  box_sum_eq cutBox_full)
open LeanProofs.IPRA.RectangularSums (boxSum subst_boxSum)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {A : PTm 3}
variable {S n q a B k : PTm 1}

/-- Accumulate the mixed bound without quantifying over arbitrary tables
inside the induction formula. Only the number of cells already used varies. -/
theorem SeedUnits.mixed_table (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n)
    (c : UnitColumn M x p a) (mix : MixedCells M x p S n q V a B A) :
    mixedBound p.E p.e p.d p.D a B (orbitValue p S n q V A)
      (boxSum A n q (var 0)) ∈ theory M x := by
  let y := pairT (pairT (Syn.shift q) (var 0)) (Syn.shift (var 0 : PTm 1))
  let φ := mixedBound (Syn.shift p.E) (Syn.shift p.e) (Syn.shift p.d) (Syn.shift p.D)
    (Syn.shift a) (Syn.shift B)
    (orbitMonomial (scaledSeed V) (packedCut A) (Syn.shift p.E) (Syn.shift p.e)
      (Syn.shift S) (Syn.shift p.d) (Syn.shift q) (Syn.shift n) y)
    (boxSum (packedCut A) (Syn.shift n) (Syn.shift q) y)
  have full := box_sum_eq (M := M) (x := x) (A := cutBox A q (n*q)) (B := A)
    (k := n) (q := q) (y := var 0) (z := var 0) (fun _ _ hi hj => cutBox_full A hi hj)
  have eq := c.pow_mul_congr (t.orbitMonomial_unit _ n u) (t.orbitMonomial_unit A n u)
    t.source (boxSum (cutBox A q (n*q)) n q (var 0)) (cut_value_full p S n q V A)
  apply (mixedBound_iff eq full).mp
  refine bounded_induction (M := M) (x := x)
    (P := fun k => mixedBound p.E p.e p.d p.D a B (orbitValue p S n q V (cutBox A q k))
      (boxSum (cutBox A q k) n q (var 0)) ∈ theory M x)
    (n*q) (BoundedTest.qf (φ := φ) trivial) ?_ (u.mixed_zero t c A B)
    (fun _ hk => u.mixed_step t c mix hk)
  intro k
  simp only [φ,y,subst_mixedBound,subst_orbitMonomial,subst_boxSum,subst_pairT,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  exact mixedBound_iff (u.slice_size t c A k _) (packedCut_total A n q k)

#print axioms SeedUnits.mixed_table

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
