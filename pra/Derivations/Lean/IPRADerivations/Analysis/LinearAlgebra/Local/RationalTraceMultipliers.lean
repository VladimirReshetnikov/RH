import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTraceExtension
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalImage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledImage

/-! # Testing integral multipliers and natural scalars on fixed members -/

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
variable {S P n A B m L R W u r : PTm 1}
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integer_regular)
open RationalStarAlgebraTraceForm (regRep algMul)

theorem CyclicDescent.multiplier_of_fixed (t : CyclicDescent M x p q S P n)
    (f : Separates M x p.enlarged.E S p.d n A B m)
    (a : fullIdeal p.enlarged.E L p.d ∈ theory M x)
    (b : fullIdeal p.enlarged.E R p.d ∈ theory M x)
    (stable : MapsIdeal M x L L p.d S)
    (iu : integerRect u p.d one ∈ theory M x)
    (fixed : ∀ {X}, InIdeal M x L p.d X →
      matEq (matMul S X p.d p.d one) X p.d one ∈ theory M x →
      InIdeal M x R p.d (algMul p.enlarged.E p.d u X))
    {Y : PTm 1} (y : InIdeal M x L p.d Y) :
    InIdeal M x R p.d (algMul p.enlarged.E p.d u Y) := by
  have iw := ipra_fact [ord := t.source,iu] => integer_regular ord.andE₂.andE₁ iu
  refine t.maps_of_fixed f a b stable iw ?_ fixed y
  ipra_derive [ord := t.source,h := f.trace t.positive]
  exact ipra_chain matEq_trans [
    filtered_regular A B (scaledOrbit S p.d one n) m u ord.andE₁.andE₁,
    matMul_congr_right (regRep p.enlarged.E p.d u) p.d p.d p.d h,
    matMul_id_right _ _ _]

theorem CyclicDescent.scale_of_fixed (t : CyclicDescent M x p q S P n)
    (f : Separates M x p.enlarged.E S p.d n A B m)
    (a : fullIdeal p.enlarged.E L p.d ∈ theory M x)
    (b : fullIdeal p.enlarged.E R p.d ∈ theory M x)
    (stable : MapsIdeal M x L L p.d S)
    (fixed : ∀ {X}, InIdeal M x L p.d X →
      matEq (matMul S X p.d p.d one) X p.d one ∈ theory M x →
      InIdeal M x R p.d (scaleMat (natCode r) X p.d one))
    {Y : PTm 1} (y : InIdeal M x L p.d Y) :
    InIdeal M x R p.d (scaleMat (natCode r) Y p.d one) := by
  let u := scaleMat (natCode r) p.enlarged.e p.d one
  have iu := ipra_fact [ord := t.source] => integer_scale r ord.andE₂.andE₂.andE₁
  have action (Z : PTm 1) : matEq (algMul p.enlarged.E p.d u Z)
      (scaleMat (natCode r) Z p.d one) p.d one ∈ theory M x := by
    ipra_derive [ord := t.source]
    have c := ord.andE₁.andE₁
    unfold u
    ipra_alg_expr c
  have h := t.multiplier_of_fixed f a b stable iu (by
    intro X z fix
    refine (fixed z fix).congr t.source b ?_ ?_
    · ipra_derive [ord := t.source,iu,ix := z.integral]
      exact integer_product ord.andE₂.andE₁ iu ix
    · exact ipra_fact [eq := action X] => matEq_symm eq) y
  exact h.congr t.source b (ipra_fact [iy := y.integral] => integer_scale r iy) (action Y)

#print axioms CyclicDescent.multiplier_of_fixed
#print axioms CyclicDescent.scale_of_fixed

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
