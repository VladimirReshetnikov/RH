import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableLabelSymmetry
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableFactorInduction

/-! # The output counts at a row label agree with those at zero

Use the equality of two rank terms as the bounded induction formula.
The input label of the second rank is read from the current row. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {B J : PTm 1} {W : PTm 2}
  {N r t z a : PTm 1} {act : PTm 3} {p : PTm 2}
open ClassMask (labelCount)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (BoundedTest)

theorem LabelAction.row_count (ac : b.LabelAction M x W N J r act)
    (h : b.Valid M x J) (desc : b.Predecessors M x J)
    (sym : b.SymmetricLabels M x act) (rank : lt zero r ∈ theory M x)
    (hv : le one b.v ∈ theory M x) (i : PTm 1) :
    let H := labelCount b.E b.e b.d b.D act i
    let f := tableLabels b.E b.e b.d b.D b.v act
    ∀ l, lt l b.count ∈ theory M x →
      (inst2 H zero (var 0) ≐ inst2 H (inst3 f l zero (var 0)) (var 0)) ∈ theory M x := by
  intro H f
  let y := Syn.shift (var 0 : PTm 1)
  let φ := inst2 H zero y ≐ inst2 H (inst3 f (var 0) zero y) y
  refine desc.induction (P := fun l =>
    (inst2 H zero (var 0) ≐ inst2 H (inst3 f l zero (var 0)) (var 0)) ∈ theory M x)
      (BoundedTest.qf (φ := φ) trivial) ?_ ?_ ?_
  · intro l
    simp only [φ,y,Fm.subst_eq,subst_inst2,subst_inst3,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift,PTm.subst_zero]
  · ipra_derive [unit := ac.fixes h hv rank]
    ipra_rw [unit] using [subst_inst2]
  intro l t s hl ht hs eq earlier
  obtain ⟨p,_,z,_,move,_⟩ := ac.factors t ht
  have inside : lt (b.mul t s) b.limit ∈ theory M x :=
    ipra_fact [eq,hl,len := h.length] => lt_congr eq.eqSymm (.eqRefl _) (lt_of_lt_of_le hl len)
  have on := h.active (l := s) (ipra_fact [hs,hl] => lt_of_lt_of_le hs (le_of_lt hl))
  have step := ac.shift_count h sym rank ht move on i
  rw [← tableLabels_at] at step
  ipra_derive [earlier,step,eq,row := h.action ht move rank inside]
  ipra_rw [eq] at row using [subst_inst3]
  ipra_rw [row] using [subst_inst2]
  exact earlier.eqTrans step

#print axioms LabelAction.row_count

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
