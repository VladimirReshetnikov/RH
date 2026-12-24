import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassTagLaws
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassLabelPermutation

/-! # A translation descends to the labels

Translate the two unit identities. Replacing the second input by
a class with the same label then gives equal translated outputs. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {b : ClassImage} {a j T S R m H I J L : PTm 1}
  {P Q : PTm 3} {u w : PTm 1}

abbrev shifted (b : ClassImage) (T m a : PTm 1) :=
  kernelAddress b.E b.e b.d b.D T m a

def Translates (b : ClassImage) (M : PRAModel) (x : M.V) (P Q : PTm 3) (T m : PTm 1) : Prop :=
  ∀ {a u w}, b.Live M x a → b.Live M x u → b.Live M x w →
    b.Produces M x P Q a u w →
    b.Produces M x P Q (b.shifted T m a) u (b.shifted T m w)

theorem shifted_live (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (pair : kernelPair b.E b.e b.d T S R m H I J L ∈ theory M x) (ha : b.Live M x a) :
    b.Live M x (b.shifted T m a) :=
  ipra_fact [ord,pair,ha] => (kernel_permutation ord pair ha).andE₂.andE₁

theorem Translates.respects (cov : b.Translates M x P Q T m)
    (ord : orderData b.E b.e b.d b.D ∈ theory M x) (pair : kernelPair b.E b.e b.d T S R m H I J L ∈ theory M x)
    (h : b.TagLaws M x P Q) : b.Respects M x T m := by
  intro a u ha hu eq
  have unit := principal_live ord
  have left := cov unit ha ha (h.unit ha)
  have right := cov unit hu hu (h.unit hu)
  have hw := shifted_live ord pair ha
  have hz := shifted_live ord pair hu
  exact (h.replace (shifted_live ord pair unit) ha hu hw eq left).unique ord hw hz right

#print axioms shifted_live
#print axioms Translates.respects

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage
