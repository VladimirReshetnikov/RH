import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassOrbitEquality

/-! # Numbering classes modulo the image of a homomorphism -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2} {n : PTm 1} {k r i j B J : PTm 1} {G : PTm 2} {a b u v : PTm 1}

/-- Number the cosets consecutively, starting with the coset of the unit. -/
def orbitQuotient (p q : OrderProgram) (G : PTm 2) (r : PTm 1) : ClassImage :=
  ⟨q.E,q.e,q.d,q.D,orbitReader p q G r,zero⟩

private theorem zero_eq (M : PRAModel) (x : M.V) (a b : PTm 1) :
    (inst2 (zero : PTm 2) a (var 0) ≐ inst2 (zero : PTm 2) b (var 0)) ∈ theory M x := by
  simp only [inst2,ConciseIPRA.PTm.subst_zero]
  ipra_derive []
  exact .eqRefl (zero : PTm 1)

theorem ClassHom.quotient_congruence (f : ClassHom M x p q k r G) :
    (orbitQuotient p q G r).ProductCongruence M x r := by
  refine ClassImage.product_congruence f.target f.cod f.orbit_congruence ?_
  intro a u v _ _ _ _
  exact zero_eq M x _ _

theorem ClassHom.quotient_eq_iff (f : ClassHom M x p q k r G) (ha : q.Active M x a)
    (hb : q.Active M x b) :
    let d := orbitQuotient p q G r
    (d.label a ≐ d.label b) ∈ theory M x ↔
      ∃ i, p.Active M x i ∧ (a ≐ q.times r b (inst2 G i (var 0))) ∈ theory M x := by
  intro d
  rw [← f.orbit_eq_iff ha hb,ClassImage.equal_tags (b := d) f.target ha hb]
  exact ⟨And.left,fun eq => ⟨eq,zero_eq M x _ _⟩⟩

theorem ClassHom.quotient_zero_iff (f : ClassHom M x p q k r G) (ha : q.Active M x a) :
    ((orbitQuotient p q G r).label a ≐ zero) ∈ theory M x ↔
      ∃ i, p.Active M x i ∧ (a ≐ inst2 G i (var 0)) ∈ theory M x := by
  let d := orbitQuotient p q G r
  have hu := ClassImage.principal_live (b := d) f.target
  have unit := ipra_fact [ord := f.target] => ClassImage.label_principal (b := d) ord
  have tag := ClassImage.equal_tags (b := d) f.target ha hu
  rw [← f.orbit_unit_iff ha]
  constructor
  · intro e
    exact (tag.mp (ipra_fact [e,unit] => e.eqTrans unit.eqSymm)).1
  · intro e
    have eq := tag.mpr ⟨e,zero_eq M x _ _⟩
    exact ipra_fact [eq,unit] => eq.eqTrans unit

theorem ClassHom.quotient_surjective (f : ClassHom M x p q k r G)
    (hi : lt i (orbitQuotient p q G r).card ∈ theory M x) :
    ∃ a, q.Active M x a ∧ ((orbitQuotient p q G r).label a ≐ i) ∈ theory M x := by
  have h := ipra_fact [ord := f.target,hi] =>
    ClassImage.decode_spec (b := orbitQuotient p q G r) ord hi
  exact ⟨_,LeanProofs.IPRA.Foundations.GeneratedModels.mem_and_iff.mp h⟩

#print axioms ClassHom.quotient_congruence
#print axioms ClassHom.quotient_eq_iff
#print axioms ClassHom.quotient_zero_iff
#print axioms ClassHom.quotient_surjective

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
