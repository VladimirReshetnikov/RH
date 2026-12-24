import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassHomomorphism

/-! # Pulling a tag congruence back along a class homomorphism -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

def pullTag (T G : PTm 2) : PTm 2 :=
  inst2 T (inst2 G (var 0) (var 1)) (var 1)

theorem pullTag_at (T G : PTm 2) (i : PTm 1) :
    inst2 (pullTag T G) i (var 0) = inst2 T (inst2 G i (var 0)) (var 0) := by
  change Syn.subst ![i,var 0] (pullTag T G) = _
  simp only [pullTag,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {k r : PTm 1} {T G : PTm 2}

theorem ClassHom.pullback (f : ClassHom M x p q k r G)
    (t : ClassImage.TagCongruence M x q.E q.e q.d q.D r T) :
    ClassImage.TagCongruence M x p.E p.e p.d p.D k (pullTag T G) := by
  intro a u v ha hu hv eq
  rw [pullTag_at,pullTag_at] at eq ⊢
  have step := t (f.active ha) (f.active hu) (f.active hv) eq
  ipra_derive [step,l := f.mul ha hu,s := f.mul ha hv]
  exact ipra_chain [congrInst2 T l (.eqRefl (var 0)),step,← congrInst2 T s (.eqRefl (var 0))]

theorem ClassImage.ProductCongruence.encoder {b : ClassImage} (c : b.ProductCongruence M x k) :
    ClassImage.TagCongruence M x b.E b.e b.d b.D k b.encoder := by
  intro a u v ha hu hv eq
  rw [ClassImage.encoder_at,ClassImage.encoder_at] at eq ⊢
  exact c ha hu hv eq

#print axioms pullTag_at
#print axioms ClassHom.pullback
#print axioms ClassImage.ProductCongruence.encoder

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
