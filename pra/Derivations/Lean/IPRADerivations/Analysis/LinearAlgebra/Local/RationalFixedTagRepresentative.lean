import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassHomomorphism
import IPRADerivations.Foundations.BoundedSyntaxSearch

/-! # First active fixed address with a prescribed tag

An active address equals the result of the bounded class search, so it
is at most the search limit even without any order hypotheses. Include
that endpoint in the search. Only the tag of the input is used. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.OrderProgram

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Foundations.BoundedReflection (wit)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula leastAt leastAt_bound
  leastAt_le leastAt_hit subst_pack)

private def tagTest (p : OrderProgram) (σ F : PTm 2) : BFm 3 :=
  let active := stabilizerActive p.E p.e p.d p.D
  .and (.eq (inst2 active (var 0) (var 2)) one)
    (.and (.eq (inst2 σ (var 0) (var 2)) (var 0))
      (.eq (inst2 F (var 0) (var 2)) (var 1)))

private def tagSearch (p : OrderProgram) (σ F : PTm 2) : PTm 2 :=
  leastAt (tagTest p σ F) (inst1 (succ (classLimit p.d p.D)) (var 1)) ![var 0,var 1]

def fixedTagRep (p : OrderProgram) (σ F : PTm 2) : PTm 2 :=
  inst2 (tagSearch p σ F) (inst2 F (var 0) (var 1)) (var 1)

private theorem tagTest_at (p : OrderProgram) (σ F : PTm 2) (i y : PTm 1) :
    (formula (tagTest p σ F)).subst (Fin.cons i ![y,var 0]) =
      ((classBit p.E p.e p.d p.D i ≐ one) ⋏ (inst2 σ i (var 0) ≐ i) ⋏
        (inst2 F i (var 0) ≐ y)) := by
  rw [← stabilizerActive_at]
  simp only [tagTest,formula,Fm.subst_and,Fm.subst_eq,subst_inst2,Syn.subst_var,InductTactics.subst_one]
  rfl

private theorem tagSearch_at (p : OrderProgram) (σ F : PTm 2) (y : PTm 1) :
    inst2 (tagSearch p σ F) y (var 0) =
      leastAt (tagTest p σ F) (succ (classLimit p.d p.D)) ![y,var 0] := by
  change Syn.subst ![y,var 0] (tagSearch p σ F) = _
  simp only [tagSearch,leastAt,wit,Search.mu,subst_ap2,subst_pack,subst_inst1,
    Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var]
  congr 2
  funext j
  fin_cases j <;> rfl

private theorem rep_at (p : OrderProgram) (σ F : PTm 2) (a : PTm 1) :
    inst2 (p.fixedTagRep σ F) a (var 0) =
      inst2 (tagSearch p σ F) (inst2 F a (var 0)) (var 0) := by
  change Syn.subst ![a,var 0] (p.fixedTagRep σ F) = _
  simp only [fixedTagRep,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {σ F : PTm 2} {a b : PTm 1}

private theorem active_bound {Γ : List (Fm PTm 1)} (ha : Γ ⊢[PRAAx] classBit p.E p.e p.d p.D a ≐ one) :
    Γ ⊢[PRAAx] lt a (succ (classLimit p.d p.D)) := by
  have bound : Γ ⊢[PRAAx] le (classIndex p.E p.e p.d p.D (classBasis p.d p.D a))
      (classLimit p.d p.D) := by
    unfold classIndex
    exact leastAt_bound _ _ _
  exact Common.lt_succ_of_le (le_congr (classBit_spec ha).andE₂ (.eqRefl _) bound)

theorem fixedTagRep_spec (F : PTm 2) (ha : p.Active M x a)
    (fix : (inst2 σ a (var 0) ≐ a) ∈ theory M x) :
    let i := inst2 (p.fixedTagRep σ F) a (var 0)
    p.Active M x i ∧ (inst2 σ i (var 0) ≐ i) ∈ theory M x ∧
      (inst2 F i (var 0) ≐ inst2 F a (var 0)) ∈ theory M x := by
  dsimp only
  rw [rep_at,tagSearch_at]
  refine (mem_and_iff.mp ?_).imp_right mem_and_iff.mp
  ipra_derive [ha,fix]
  have lt := active_bound (p := p) ha
  let y := inst2 F a (var 0)
  have hit := Prf.andI ha (Prf.andI fix (Prf.eqRefl y))
  rw [← tagTest_at] at hit
  let N := succ (classLimit p.d p.D)
  have ok := lt_of_le_of_lt (leastAt_le (tagTest p σ F) N ![y,var 0] hit) lt
  have h := leastAt_hit (tagTest p σ F) N ![y,var 0] ok
  rw [tagTest_at] at h
  exact h

theorem fixedTagRep_eq (p : OrderProgram) (σ : PTm 2)
    (eq : (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) :
    (inst2 (p.fixedTagRep σ F) a (var 0) ≐ inst2 (p.fixedTagRep σ F) b (var 0)) ∈ theory M x := by
  rw [rep_at,rep_at]
  exact ipra_fact [eq] => congrInst2 (tagSearch p σ F) eq (.eqRefl (var 0))

#print axioms fixedTagRep_spec
#print axioms fixedTagRep_eq

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.OrderProgram
