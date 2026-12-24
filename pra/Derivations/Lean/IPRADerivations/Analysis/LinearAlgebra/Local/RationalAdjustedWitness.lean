import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdjustedOrbit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitHilbert90
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedClassUnit

/-! # Constructing the twisting column for two fixed classes -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1750000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open LeanProofs.IPRA.Foundations.GeneratedModels (mem_and_iff)
open RationalImageTransport (integer_scale)
open RationalOrthogonalBasis (vecZero)
open RationalStarAlgebraTraceForm (algMul)

structure AdjustedWitness (M : PRAModel) (x : M.V) (p : OrderProgram)
    (S C D w γ : PTm 1) : Prop where
  left : integerRect C p.d one ∈ theory M x
  left_live : neg (vecZero C p.d) ∈ theory M x
  right : integerRect D p.d one ∈ theory M x
  right_live : neg (vecZero D p.d) ∈ theory M x
  factor : integerRect w p.d one ∈ theory M x
  integral : integerRect γ p.d one ∈ theory M x
  live : neg (vecZero γ p.d) ∈ theory M x
  equation : matEq (algMul p.E p.d C (matMul S γ p.d p.d one))
    (algMul p.E p.d (algMul p.E p.d D w) γ) p.d one ∈ theory M x

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n A B m U V b c w η θ L R : PTm 1}

theorem PeriodicAction.adjusted_witness (t : PeriodicAction M x p S n)
    (f : Separates M x p.E S p.d n A B m)
    (a : MemberHomothety M x p.E p.d L (actionIdeal p S n L) U b)
    (z : MemberHomothety M x p.E p.d R (actionIdeal p S n R) V c)
    (u : matEq (orbitProduct p.E p.e S p.d U n)
      (scaleMat (natCode (pw b n)) η p.d one) p.d one ∈ theory M x)
    (v : matEq (orbitProduct p.E p.e S p.d V n)
      (scaleMat (natCode (pw c n)) θ p.d one) p.d one ∈ theory M x)
    (iw : integerRect w p.d one ∈ theory M x) (lw : neg (vecZero w p.d) ∈ theory M x)
    (link : matEq (algMul p.E p.d η (orbitProduct p.E p.e S p.d w n)) θ p.d one ∈ theory M x) :
    let C := scaleMat (natCode b) V p.d one
    let D := scaleMat (natCode c) U p.d one
    let γ := orbitWitness p.E p.e S p.d C (algMul p.E p.d D w) n
    AdjustedWitness M x p S C D w γ := by
  have ord := t.source
  have ic := ipra_fact [iv := z.integral] => integer_scale b iv
  have id := ipra_fact [iu := a.integral] => integer_scale c iu
  have lc := ipra_fact [ord,hb := a.positive,lv := z.live] => scaled_live ord.andE₁.andE₁ hb lv
  have ld := ipra_fact [ord,hc := z.positive,lu := a.live] => scaled_live ord.andE₁.andE₁ hc lu
  have ix := ipra_fact [ord,id,iw] => integer_product ord.andE₂.andE₁ id iw
  have lx := ipra_fact [ord,ld,lw] => product_live ord.andE₁ ld lw
  have eq := ipra_fact [ord,act := t.action,unit := t.unit,u,v,link] =>
    adjusted_orbit ord.andE₁.andE₁ act unit u v link
  obtain ⟨ig,h⟩ := mem_and_iff.mp (t.equal_orbits f ic ix lx eq)
  obtain ⟨lg,eq⟩ := mem_and_iff.mp h
  exact ⟨ic,lc,id,ld,iw,ig,lg,eq⟩

#print axioms PeriodicAction.adjusted_witness

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
