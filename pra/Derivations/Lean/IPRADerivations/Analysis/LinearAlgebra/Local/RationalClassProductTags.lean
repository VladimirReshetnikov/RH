import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassMultiplicationLaws
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassTagLaws

/-! # Reading both tags of the computed product of classes -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {b : ClassImage} {a j T S R m H I J L : PTm 1} {k u v w : PTm 1}
open LeanProofs.IPRA.Foundations.GeneratedModels (mem_and_iff mem_iff_iff)

abbrev times (b : ClassImage) (k a u : PTm 1) := classTimes b.E b.e b.d b.D k a u

def productTag (b : ClassImage) (k : PTm 1) (f : PTm 2) : PTm 3 :=
  let up (x : PTm 1) := inst1 x (var 2)
  inst2 f (classTimes (up b.E) (up b.e) (up b.d) (up b.D) (up k) (var 0) (var 1)) (var 2)

theorem productTag_at (b : ClassImage) (k : PTm 1) (f : PTm 2) (a u : PTm 1) :
    inst3 (b.productTag k f) a u (var 0) = inst2 f (b.times k a u) (var 0) := by
  change Syn.subst ![a,u,var 0] (b.productTag k f) = _
  simp only [productTag,times,subst_inst2,subst_classTimes,subst_inst1,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,inst1_var]

theorem label_congr (b : ClassImage) (eq : (a ≐ u) ∈ theory M x) :
    (b.label a ≐ b.label u) ∈ theory M x := by
  rw [← encoder_at,← encoder_at]
  exact ipra_fact [eq] => congrInst2 b.encoder eq (.eqRefl _)

theorem produces_product (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (p : ClassPresentations M x b.E b.e b.d b.D k)
    (ha : b.Live M x a) (hu : b.Live M x u) (hw : b.Live M x w) :
    b.Produces M x (b.productTag k b.F) (b.productTag k b.G) a u w ↔
      (b.label w ≐ b.label (b.times k a u)) ∈ theory M x := by
  have h := ipra_fact [ord,hw,hit := p.active ord ha hu] => label_iff ord hw hit
  rw [Produces,productTag_at,productTag_at,← mem_and_iff]
  exact (mem_iff_iff.mp h).symm

#print axioms productTag_at
#print axioms label_congr
#print axioms produces_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage
