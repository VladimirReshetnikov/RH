import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitMembership
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicTraceIntegral

/-! # Extending ideal membership tests from the fixed elements -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra

variable {M : PRAModel} {x : M.V} {p q : OrderProgram}
variable {S P n A B m L R W u r : PTm 1}

/-- Test a linear map on fixed members. The filter then acts on the
composition of this map with the trace, recovering the original map. -/
theorem CyclicDescent.maps_of_fixed (t : CyclicDescent M x p q S P n)
    (f : Separates M x p.enlarged.E S p.d n A B m)
    (a : fullIdeal p.enlarged.E L p.d ∈ theory M x)
    (b : fullIdeal p.enlarged.E R p.d ∈ theory M x)
    (stable : MapsIdeal M x L L p.d S)
    (iw : integerRect W p.d p.d ∈ theory M x)
    (read : matEq (filtered p.enlarged.E p.d A B
      (matMul W (scaledOrbit S p.d one n) p.d p.d p.d) m) W p.d p.d ∈ theory M x)
    (fixed : ∀ {X}, InIdeal M x L p.d X →
      matEq (matMul S X p.d p.d one) X p.d one ∈ theory M x →
      InIdeal M x R p.d (matMul W X p.d p.d one)) :
    MapsIdeal M x L R p.d W := by
  let H := scaledOrbit S p.d one n
  have ih := ipra_fact [is' := t.integral] => scaledOrbit_integer one n is'
  have ip := ipra_fact [iw,ih] => integer_mul iw ih
  have trace : MapsIdeal M x L L p.d H := scaledOrbit_maps n t.source a t.integral stable
  have map : MapsIdeal M x L R p.d (matMul W H p.d p.d p.d) := by
    intro X z
    have h := fixed (trace z) (t.fixed_trace X)
    have iy := ipra_fact [ip,ix := z.integral] => integer_mul ip ix
    refine h.congr t.source b iy ?_
    ipra_derive []
    exact matEq_symm (matMul_assoc W H X p.d p.d p.d one)
  intro X z
  have y := filtered_maps t.source a b f.left f.right ip map z
  refine y.congr t.source b (ipra_fact [iw,ix := z.integral] => integer_mul iw ix) ?_
  ipra_derive [read]
  exact matMul_congr_left X p.d p.d one read

#print axioms CyclicDescent.maps_of_fixed

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
