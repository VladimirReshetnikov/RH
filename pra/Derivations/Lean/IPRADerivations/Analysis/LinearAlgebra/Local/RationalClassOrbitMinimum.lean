import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassMultiplication
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaximalOrderProgram
import IPRADerivations.Core.Fubini

/-! # Least translated image of an active ideal class

The principal class supplies an admissible starting address. The map
and the target multiplication need no algebraic laws for this search. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.AdmissibleMinimum (choose subst_choose choose_spec choose_minimal)
open LeanProofs.IPRA.Foundations.BoundedFormulas (clash)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (identityMat)

private def orbitBody (q : OrderProgram) (G : PTm 2) (r : PTm 1) : PTm 3 :=
  let up (t : PTm 1) := inst1 t (var 2)
  classTimes (up q.E) (up q.e) (up q.d) (up q.D) (up r) (var 1) (inst2 G (var 0) (var 2))

private def orbitFlag (p : OrderProgram) : PTm 2 :=
  colB (Syn.subst ![var 0,var 2] (stabilizerActive p.E p.e p.d p.D))

private def cosetChoice (p q : OrderProgram) (G : PTm 2) (r a : PTm 1) :=
  choose (colB (orbitBody q G r)) (orbitFlag p)
    (classIndex p.E p.e p.d p.D (identityMat p.d)) (classLimit p.d p.D) (pairT a (var 0))

def orbitReader (p q : OrderProgram) (G : PTm 2) (r : PTm 1) : PTm 2 :=
  let z : PTm 2 := pairT (var 0) (var 1)
  let score := colB (orbitBody q G r)
  let j := classIndex p.E p.e p.d p.D (identityMat p.d)
  inst2 score (choose score (orbitFlag p) (inst1 j (var 1))
    (inst1 (classLimit p.d p.D) (var 1)) z) z

private theorem reader_at (p q : OrderProgram) (G : PTm 2) (r a : PTm 1) :
    inst2 (orbitReader p q G r) a (var 0) =
      inst2 (colB (orbitBody q G r)) (cosetChoice p q G r a) (pairT a (var 0)) := by
  change Syn.subst ![a,var 0] (orbitReader p q G r) = _
  simp only [orbitReader,cosetChoice,subst_inst2,subst_choose,subst_inst1,subst_pairT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

variable {Γ : List (Fm PTm 1)}

private theorem score_at (q : OrderProgram) (G : PTm 2) (r a i : PTm 1) :
    Γ ⊢[PRAAx] inst2 (colB (orbitBody q G r)) i (pairT a (var 0)) ≐
      classTimes q.E q.e q.d q.D r a (inst2 G i (var 0)) := by
  have eq : inst3 (orbitBody q G r) i a (var 0) =
      classTimes q.E q.e q.d q.D r a (inst2 G i (var 0)) := by
    change Syn.subst ![i,a,var 0] (orbitBody q G r) = _
    simp only [orbitBody,subst_classTimes,subst_inst2,subst_inst1,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,inst1_var]
  rw [← eq]
  exact Fubini.col_pt _ _ _ _

private theorem flag_at (p : OrderProgram) (a i : PTm 1) :
    Γ ⊢[PRAAx] inst2 (orbitFlag p) i (pairT a (var 0)) ≐ classBit p.E p.e p.d p.D i := by
  rw [← stabilizerActive_at,← inst3_ignore_parameter _ i a (var 0)]
  exact Fubini.col_pt _ _ _ _

private theorem flag_on (p : OrderProgram) (a : PTm 1) {i : PTm 1}
    (hi : Γ ⊢[PRAAx] classBit p.E p.e p.d p.D i ≐ one) :
    Γ ⊢[PRAAx] neg (inst2 (orbitFlag p) i (pairT a (var 0)) ≐ zero) :=
  .impI (clash _ Prf.hyp0 ((flag_at p a i).eqTrans hi.wk))

variable {M : PRAModel} {x : M.V} {p : OrderProgram}

theorem orbit_attained (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (q : OrderProgram) (G : PTm 2) (r a : PTm 1) :
    ∃ i, (classBit p.E p.e p.d p.D i ≐ one) ∈ theory M x ∧
      (inst2 (orbitReader p q G r) a (var 0) ≐
        classTimes q.E q.e q.d q.D r a (inst2 G i (var 0))) ∈ theory M x := by
  refine ⟨cosetChoice p q G r a,?_,?_⟩
  · ipra_derive [ord]
    ipra_rcases class_list ord (order_ideal ord) as ⟨lt,start,_⟩
    have nz := (choose_spec (colB (orbitBody q G r)) (orbitFlag p) lt (flag_on p a start)).andE₂
    ipra_rcases classBit_cases p.E p.e p.d p.D (cosetChoice p q G r a) as off | on with [nz]
    · exact .botE _ (nz.impE ((flag_at p a _).eqTrans off))
    · exact on
  · rw [reader_at]
    ipra_derive []
    exact score_at q G r a _

theorem orbit_le (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (q : OrderProgram) (G : PTm 2) (r a : PTm 1) {i : PTm 1}
    (hi : (classBit p.E p.e p.d p.D i ≐ one) ∈ theory M x) :
    le (inst2 (orbitReader p q G r) a (var 0))
      (classTimes q.E q.e q.d q.D r a (inst2 G i (var 0))) ∈ theory M x := by
  rw [reader_at]
  ipra_derive [ord,hi]
  ipra_rcases class_list ord (order_ideal ord) as ⟨lt,start,_⟩
  exact le_congr (.eqRefl _) (score_at q G r a i)
    (choose_minimal (colB (orbitBody q G r)) (orbitFlag p) lt (flag_on p a start)
      (class_entry ord hi).andE₁ (flag_on p a hi))

#print axioms orbit_attained
#print axioms orbit_le

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
