import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFixedSelector
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassLabelPrograms
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # A kernel preserving every active class label fixes the image -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)
open RationalPermutationMatrix (fixesAll)

variable {M : PRAModel} {x : M.V} {b : ClassImage} {T m : PTm 1}

theorem move_fixed (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (fixed : ∀ a, (classBit b.E b.e b.d b.D a ≐ one) ∈ theory M x →
      (b.label (kernelAddress b.E b.e b.d b.D T m a) ≐ b.label a) ∈ theory M x) :
    fixesAll (b.move T m) b.card (var 0) ∈ theory M x := by
  rw [fixesAll,bounded_iff M x]
  case q => exact trivial
  intro j hj
  simp only [Fm.subst_eq,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,move_at]
  have d := ipra_fact [ord,hj] => decode_spec ord hj
  have h := fixed _ (ipra_fact [d] => d.andE₁)
  exact ipra_fact [h,d] => h.eqTrans d.andE₂

#print axioms move_fixed

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage
