import IPRADerivations.Algebra.FiniteAlgebra.TranslationPacking

/-! # Comparing a packing and a cover for two endomorphisms -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.BoundedClasses (imageSize)

variable {M : PRAModel} {x : M.V} {p : TranslationTable} {F G U V : PTm 2}
variable {a b i j k r s u v w : PTm 1}

/-- Every element of the kernel of F is covered by one row of V
translated by an element of the image of G. -/
def Covering (M : PRAModel) (x : M.V) (p : TranslationTable) (F G V : PTm 2) (b : PTm 1) : Prop :=
  ∀ {r}, lt r p.size ∈ theory M x → (read F r ≐ p.e) ∈ theory M x →
    ∃ j k, lt j p.size ∈ theory M x ∧ lt k b ∈ theory M x ∧
      (p.mul (read V k) (read G j) ≐ r) ∈ theory M x

theorem Covering.bound (c : Covering M x p F G V b) (l : Laws M x p) (f : Hom M x p F) :
    le p.size ((imageSize F p.size (var 0) * imageSize G p.size (var 0)) * b) ∈ theory M x := by
  refine image_box_surjection (p.cover G V) ?_
  intro y hy i hi eq
  obtain ⟨r,hr,kernel,e⟩ := l.kernel_factor f hi hy eq
  obtain ⟨j,k,hj,hk,t⟩ := c hr kernel
  refine ⟨j,k,hj,hk,?_⟩
  intro v _ same
  rw [cover_at]
  ipra_derive [same,e,t]
  have a := (congrInst3 p.op (.eqRefl _) same.eqSymm (.eqRefl (var 0))).eqTrans t
  exact (congrInst3 p.op (.eqRefl i) a (.eqRefl (var 0))).eqTrans e

/-- Compare two quotient sizes by cancelling the same two image sizes.
Only one of the two composites needs to vanish. -/
theorem Packing.le_cover (t : Packing M x p F G U a) (c : Covering M x p F G V b)
    (l : Laws M x p) (f : Hom M x p F) (g : Hom M x p G)
    (zero : ∀ {i}, lt i p.size ∈ theory M x → (read G (read F i) ≐ p.e) ∈ theory M x) :
    le a b ∈ theory M x :=
  image_box_compare l.positive (t.bound l f g zero) (c.bound l f)

#print axioms Covering.bound
#print axioms Packing.le_cover

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable
