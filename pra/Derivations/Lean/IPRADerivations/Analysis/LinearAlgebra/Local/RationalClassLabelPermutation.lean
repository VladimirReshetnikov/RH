import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassLabelPrograms
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationMaps

/-! # Permutations induced on the image of the tags

Each kernel must respect equality of labels. Then the inverse on
class addresses descends to an inverse on the image. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {b : ClassImage} {a j T S R m H I J L : PTm 1}
open RationalPermutationSum (permutes permutes_of_maps)

def Respects (b : ClassImage) (M : PRAModel) (x : M.V) (T m : PTm 1) : Prop :=
  ∀ a u, (classBit b.E b.e b.d b.D a ≐ one) ∈ theory M x →
    (classBit b.E b.e b.d b.D u ≐ one) ∈ theory M x → (b.label a ≐ b.label u) ∈ theory M x →
    (b.label (kernelAddress b.E b.e b.d b.D T m a) ≐
      b.label (kernelAddress b.E b.e b.d b.D T m u)) ∈ theory M x

theorem Respects.move_label (h : b.Respects M x T m) (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (on : (classBit b.E b.e b.d b.D a ≐ one) ∈ theory M x) :
    (inst2 (b.move T m) (b.label a) (var 0) ≐
      b.label (kernelAddress b.E b.e b.d b.D T m a)) ∈ theory M x := by
  have d := ipra_fact [ord,on] => decode_spec ord (label_lt ord on)
  rw [move_at]
  exact h _ _ (ipra_fact [d] => d.andE₁) on (ipra_fact [d] => d.andE₂)

private theorem inverse (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (pair : kernelPair b.E b.e b.d T S R m H I J L ∈ theory M x)
    (back : b.Respects M x S m) (j : PTm 1) (hj : lt j b.card ∈ theory M x) :
    lt (inst2 (b.move T m) j (var 0)) b.card ∈ theory M x ∧
    (inst2 (b.move S m) (inst2 (b.move T m) j (var 0)) (var 0) ≐ j) ∈ theory M x := by
  rw [move_at b T]
  have d := ipra_fact [ord,hj] => decode_spec ord hj
  have k := ipra_fact [ord,pair,d] => kernel_permutation ord pair d.andE₁
  have on := ipra_fact [k] => k.andE₂.andE₁
  refine ⟨ipra_fact [ord,on] => label_lt ord on,?_⟩
  ipra_derive [eq := back.move_label ord on,k,d]
  have step := congrInst2 b.encoder k.andE₂.andE₂ (.eqRefl (var 0))
  rw [encoder_at,encoder_at] at step
  exact ipra_chain [eq,step,d.andE₂]

theorem move_permutation (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (pair : kernelPair b.E b.e b.d T S R m H I J L ∈ theory M x)
    (f : b.Respects M x T m) (g : b.Respects M x S m) :
    permutes (b.move T m) (b.move S m) b.card (var 0) ∈ theory M x := by
  have rev := ipra_fact [ord,pair] => kernelPair_swap ord.andE₁.andE₁ pair
  exact permutes_of_maps (inverse ord pair g) (inverse ord rev f)

#print axioms Respects.move_label
#print axioms move_permutation

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage
