import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassLabelPermutation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationSection

/-! # Forward compatibility gives a permutation of labels

The complementary kernel gives a bounded section on the image, so
compatibility with equality of labels suffices in the forward direction. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalPermutationSum (permutes permutes_of_section)
open private inverse from IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassLabelPermutation

variable {M : PRAModel} {x : M.V} {b : ClassImage} {T S R m H I J L : PTm 1}

theorem move_forward (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (pair : kernelPair b.E b.e b.d T S R m H I J L ∈ theory M x)
    (f : b.Respects M x T m) :
    permutes (b.move T m) (b.move S m) b.card (var 0) ∈ theory M x := by
  have rev := ipra_fact [ord,pair] => kernelPair_swap ord.andE₁.andE₁ pair
  exact permutes_of_section (inverse ord rev f)

#print axioms move_forward

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage
