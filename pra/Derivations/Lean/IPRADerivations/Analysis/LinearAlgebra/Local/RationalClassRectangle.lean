import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassNumber
import IPRADerivations.Foundations.GeneratedModels.RectangleCounting

/-! # Counting classes by a rectangular table of products -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {k i j a b u : PTm 1} {N R : PTm 1} {F G : PTm 2}
open LeanProofs.IPRA.Foundations.GeneratedModels (rectangle_injection rectangle_surjection)

private def grid (p : OrderProgram) (k : PTm 1) (F G : PTm 2) : PTm 3 :=
  let up (x : PTm 1) := inst1 x (var 2)
  inst2 p.classes.encoder (classTimes (up p.E) (up p.e) (up p.d) (up p.D) (up k)
    (inst2 F (var 0) (var 2)) (inst2 G (var 1) (var 2))) (var 2)

private theorem grid_at (p : OrderProgram) (k : PTm 1) (F G : PTm 2) (i j : PTm 1) :
    inst3 (grid p k F G) i j (var 0) =
      p.classes.label (p.times k (inst2 F i (var 0)) (inst2 G j (var 0))) := by
  rw [← ClassImage.encoder_at]
  change Syn.subst ![i,j,var 0] (grid p k F G) = _
  simp only [grid,OrderProgram.times,subst_inst2,subst_classTimes,subst_inst1,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,inst1_var]

theorem OrderProgram.grid_le (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (c : ClassPresentations M x p.E p.e p.d p.D k)
    (l : ∀ i, lt i N ∈ theory M x → p.Active M x (inst2 F i (var 0)))
    (s : ∀ j, lt j R ∈ theory M x → p.Active M x (inst2 G j (var 0)))
    (inj : ∀ i j u v, lt i N ∈ theory M x → lt j R ∈ theory M x →
      lt u N ∈ theory M x → lt v R ∈ theory M x →
      (p.times k (inst2 F i (var 0)) (inst2 G j (var 0)) ≐
        p.times k (inst2 F u (var 0)) (inst2 G v (var 0))) ∈ theory M x →
      (i ≐ u) ∈ theory M x ∧ (j ≐ v) ∈ theory M x) :
    le (N * R) p.classNumber ∈ theory M x := by
  refine rectangle_injection (grid p k F G) ?_ ?_
  · intro i j hi hj
    rw [grid_at]
    exact ClassImage.in_range (d := p.classes) ord (c.active ord (l _ hi) (s _ hj))
  intro i j u v hi hj hu hv eq
  rw [grid_at,grid_at] at eq
  exact inj i j u v hi hj hu hv ((OrderProgram.class_eq_iff ord
    (c.active ord (l _ hi) (s _ hj)) (c.active ord (l _ hu) (s _ hv))).mp eq)

theorem OrderProgram.le_grid (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (onto : ∀ a, p.Active M x a → ∃ i j, lt i N ∈ theory M x ∧ lt j R ∈ theory M x ∧
      (p.times k (inst2 F i (var 0)) (inst2 G j (var 0)) ≐ a) ∈ theory M x) :
    le p.classNumber (N * R) ∈ theory M x := by
  refine rectangle_surjection (grid p k F G) ?_
  intro a ha
  obtain ⟨on,e⟩ := ClassImage.at_index (d := p.classes) ord ha
  obtain ⟨i,j,hi,hj,eq⟩ := onto _ on
  refine ⟨i,j,hi,hj,?_⟩
  rw [grid_at]
  exact ipra_fact [e,h := p.classes.label_congr eq] => h.eqTrans e

#print axioms OrderProgram.grid_le
#print axioms OrderProgram.le_grid

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
