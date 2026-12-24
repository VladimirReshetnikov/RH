import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassOrbitQuotient
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassTagPullback

/-! # Joint labels using a quotient of the target class group -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2} {n : PTm 1} {k r i j B J : PTm 1} {G : PTm 2} {a b u v : PTm 1} {s : OrderProgram} {m : PTm 1} {F U : PTm 2}

def jointQuotient (p s q : OrderProgram) (F G U : PTm 2) (r : PTm 1) : ClassImage :=
  ⟨p.E,p.e,p.d,p.D,F,pullTag (orbitQuotient s q U r).encoder G⟩

theorem ClassHom.joint_congruence (f : ClassHom M x p q k r G) (g : ClassHom M x s q m r U)
    (h : ClassImage.TagCongruence M x p.E p.e p.d p.D k F) :
    (jointQuotient p s q F G U r).ProductCongruence M x k :=
  ClassImage.product_congruence f.source f.dom h (f.pullback (ClassImage.ProductCongruence.encoder
    (b := orbitQuotient s q U r) (k := r) g.quotient_congruence))

theorem joint_second (p s q : OrderProgram) (F G U : PTm 2) (r i : PTm 1) :
    inst2 (jointQuotient p s q F G U r).G i (var 0) =
      (orbitQuotient s q U r).label (inst2 G i (var 0)) := by
  unfold jointQuotient
  exact (pullTag_at _ _ _).trans (ClassImage.encoder_at _ _)

theorem ClassHom.joint_zero_iff (f : ClassHom M x p q k r G) (g : ClassHom M x s q m r U)
    (F : PTm 2) (hi : p.Active M x i) :
    ((jointQuotient p s q F G U r).label i ≐ zero) ∈ theory M x ↔
      (inst2 F i (var 0) ≐ inst2 F p.principal (var 0)) ∈ theory M x ∧
      ∃ j, s.Active M x j ∧ (inst2 G i (var 0) ≐ inst2 U j (var 0)) ∈ theory M x := by
  let b := jointQuotient p s q F G U r
  let d := orbitQuotient s q U r
  have ord : orderData b.E b.e b.d b.D ∈ theory M x := f.source
  have a := ClassImage.principal_live (b := b) ord
  have tag := ClassImage.equal_tags (b := b) ord hi a
  have unit := ipra_fact [ord] => ClassImage.label_principal (b := b) ord
  have z : (inst2 b.G b.principal (var 0) ≐ zero) ∈ theory M x := by
    rw [joint_second]
    exact ipra_fact [ord := g.target,e := d.label_congr f.unit] =>
      e.eqTrans (ClassImage.label_principal (b := d) ord)
  rw [← g.quotient_zero_iff (f.active hi),← joint_second p s q F G U r i]
  constructor
  · intro h
    obtain ⟨l,u⟩ := tag.mp (ipra_fact [h,unit] => h.eqTrans unit.eqSymm)
    exact ⟨l,ipra_fact [u,z] => u.eqTrans z⟩
  · rintro ⟨l,u⟩
    have eq := tag.mpr ⟨l,ipra_fact [u,z] => u.eqTrans z.eqSymm⟩
    exact ipra_fact [eq,unit] => eq.eqTrans unit

#print axioms ClassHom.joint_congruence
#print axioms joint_second
#print axioms ClassHom.joint_zero_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
