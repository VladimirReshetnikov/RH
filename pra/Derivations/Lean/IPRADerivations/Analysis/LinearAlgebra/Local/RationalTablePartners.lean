import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPartner
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableProgram

/-! # Reading a whole list of computed partners

The second multiplier is determined by the first multiplier, the
modulus and the order. Replacing that field leaves every degree
and the test on each occupied row unchanged. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

def partners (b : ClassTable) : PTm 2 :=
  let lift (u : PTm 1) : PTm 2 := inst1 u (var 1)
  kernelPartner (lift b.E) (lift b.e) (lift b.d) b.T b.m

def withPartners (b : ClassTable) : ClassTable := { b with S := b.partners }

theorem right_partner (b : ClassTable) (t : PTm 1) :
    b.withPartners.right t = kernelPartner b.E b.e b.d (b.left t) (b.modulus t) := by
  simp only [right,withPartners,partners,inst2,subst_kernelPartner,subst_inst1,
    Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var]
  rfl

variable {b : ClassTable} {M : PRAModel} {x : M.V} {t : PTm 1}

theorem partner_at (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (hp : le one (b.modulus t) ∈ theory M x)
    (k : PrimeKernel M x b.E b.d (b.modulus t) (b.left t))
    (h : MaximalAt M x b.E b.d (b.modulus t)) :
    ∃ R H I J L, kernelPair b.E b.e b.d (b.left t) (b.withPartners.right t)
      R (b.modulus t) H I J L ∈ theory M x := by
  rw [right_partner]
  exact k.partner_spec ord hp h

#print axioms right_partner
#print axioms partner_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
