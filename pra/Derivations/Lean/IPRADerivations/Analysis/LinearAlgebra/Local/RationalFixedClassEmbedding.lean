import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedClassReader
import IPRADerivations.Foundations.GeneratedModels.RectangleEmbedding

/-! # Bound fixed classes using a tag and a target ideal class -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1750000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {σ G F : PTm 2} {J : PTm 3}
variable {k r h m n i j u v : PTm 1}
open LeanProofs.IPRA.Foundations.GeneratedModels (rectangle_embedding)

/-- On a fixed class a and j < m, give a tag F(a) < h and an active target
class J(a,j). Together they determine the two inputs. -/
structure FixedClassEmbedding (M : PRAModel) (x : M.V) (p q : OrderProgram)
    (σ : PTm 2) (h m : PTm 1) (F : PTm 2) (J : PTm 3) : Prop where
  tag : ∀ {a}, p.Active M x a → (inst2 σ a (var 0) ≐ a) ∈ theory M x →
    lt (inst2 F a (var 0)) h ∈ theory M x
  active : ∀ {a j}, p.Active M x a → (inst2 σ a (var 0) ≐ a) ∈ theory M x →
    lt j m ∈ theory M x → q.Active M x (inst3 J a j (var 0))
  recover : ∀ {a b j v}, p.Active M x a → (inst2 σ a (var 0) ≐ a) ∈ theory M x →
    p.Active M x b → (inst2 σ b (var 0) ≐ b) ∈ theory M x →
    lt j m ∈ theory M x → lt v m ∈ theory M x →
    (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x →
    (inst3 J a j (var 0) ≐ inst3 J b v (var 0)) ∈ theory M x →
    (a ≐ b) ∈ theory M x ∧ (j ≐ v) ∈ theory M x

private def tagAt (p : OrderProgram) (σ F : PTm 2) : PTm 3 :=
  inst2 F (inst2 (p.fixedAt σ) (var 0) (var 2)) (var 2)

private def rankAt (p q : OrderProgram) (σ : PTm 2) (J : PTm 3) : PTm 3 :=
  inst2 q.classes.encoder (inst3 J (inst2 (p.fixedAt σ) (var 0) (var 2)) (var 1) (var 2)) (var 2)

private theorem tag_read (p : OrderProgram) (σ F : PTm 2) (i j : PTm 1) :
    inst3 (tagAt p σ F) i j (var 0) = inst2 F (inst2 (p.fixedAt σ) i (var 0)) (var 0) := by
  change Syn.subst ![i,j,var 0] (tagAt p σ F) = _
  simp only [tagAt,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]

private theorem rank_read (p q : OrderProgram) (σ : PTm 2) (J : PTm 3) (i j : PTm 1) :
    inst3 (rankAt p q σ J) i j (var 0) =
      q.classes.label (inst3 J (inst2 (p.fixedAt σ) i (var 0)) j (var 0)) := by
  rw [← ClassImage.encoder_at]
  change Syn.subst ![i,j,var 0] (rankAt p q σ J) = _
  simp only [rankAt,subst_inst2,subst_inst3,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem FixedClassEmbedding.bound (b : FixedClassEmbedding M x p q σ h m F J)
    (s : ClassHom M x p p k k σ) (ord : orderData q.E q.e q.d q.D ∈ theory M x) :
    le (p.fixedCount σ * m) (h * q.classNumber) ∈ theory M x := by
  refine rectangle_embedding (tagAt p σ F) (rankAt p q σ J) ?_ ?_
  · intro i j hi hj
    rw [tag_read,rank_read]
    obtain ⟨a,f⟩ := s.fixedAt_spec hi
    exact ⟨b.tag a f,ClassImage.in_range (d := q.classes) ord (b.active a f hj)⟩
  intro i j u v hi hj hu hv tag rank
  rw [tag_read,tag_read] at tag
  rw [rank_read,rank_read] at rank
  obtain ⟨a,f⟩ := s.fixedAt_spec hi
  obtain ⟨d,g⟩ := s.fixedAt_spec hu
  have eq := (OrderProgram.class_eq_iff ord (b.active a f hj) (b.active d g hv)).mp rank
  obtain ⟨same,id⟩ := b.recover a f d g hj hv tag eq
  exact ⟨OrderProgram.image_injective (G := p.fixedReader σ) s.source hi hu same,id⟩

#print axioms FixedClassEmbedding.bound

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
