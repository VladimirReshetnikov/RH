import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassHomothety
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTraceMultipliers

/-! # Testing homotheties of stable ideals on their fixed members -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram}
variable {S P I n A B m L R W u r : PTm 1}
open RationalOrthogonalBasis (vecZero)
open RationalStarAlgebraTraceForm (algMul)
open RationalImageTransport (integer_scale)

theorem CyclicDescent.homothety_of_fixed (t : CyclicDescent M x p q S P n)
    (f : Separates M x p.enlarged.E S p.d n A B m)
    (a : fullIdeal p.enlarged.E L p.d ∈ theory M x)
    (b : fullIdeal p.enlarged.E R p.d ∈ theory M x)
    (sl : MapsIdeal M x L L p.d S)
    (sr : MapsIdeal M x R R p.d S)
    (iu : integerRect u p.d one ∈ theory M x) (lu : neg (vecZero u p.d) ∈ theory M x)
    (hr : le one r ∈ theory M x)
    (forward : ∀ {X}, InIdeal M x R p.d X →
      matEq (matMul S X p.d p.d one) X p.d one ∈ theory M x →
      ∃ Y, InIdeal M x L p.d Y ∧ matEq (algMul p.enlarged.E p.d u X)
        (scaleMat (natCode r) Y p.d one) p.d one ∈ theory M x)
    (back : ∀ {Y}, InIdeal M x L p.d Y →
      matEq (matMul S Y p.d p.d one) Y p.d one ∈ theory M x →
      ∃ X, InIdeal M x R p.d X ∧ matEq (algMul p.enlarged.E p.d u X)
        (scaleMat (natCode r) Y p.d one) p.d one ∈ theory M x) :
    MemberHomothety M x p.enlarged.E p.d L R u r := by
  have ord := t.source
  refine ⟨iu,lu,hr,?_,?_⟩
  · intro X z
    have sa := ipra_fact [ord,a,hr] => dilation_full ord a hr
    refine InIdeal.unscale (t.multiplier_of_fixed f b sa sr iu ?_ z) ord a hr
    intro Z w fix
    obtain ⟨Y,y,eq⟩ := forward w fix
    exact (scaled_image_iff ord a hr).mpr ⟨(w.left ord b iu).integral,Y,y,eq⟩
  · intro Y y
    have mb := ipra_fact [ord,b,iu,lu] => multiplied_full ord b iu lu
    have h := t.scale_of_fixed (r := r) f a mb sl (by
      intro Z w fix
      obtain ⟨X,z,eq⟩ := back w fix
      exact (in_multiplied_iff ord b iu lu).mpr ⟨ipra_fact [iw := w.integral] => integer_scale r iw,
        X,z,ipra_fact [eq] => matEq_symm eq⟩) y
    obtain ⟨X,z,eq⟩ := ((in_multiplied_iff ord b iu lu).mp h).2
    exact ⟨X,z,ipra_fact [eq] => matEq_symm eq⟩

#print axioms CyclicDescent.homothety_of_fixed

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
