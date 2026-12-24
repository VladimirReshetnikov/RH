import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitClassMinimum
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitCosetCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitCosetTest

/-! # A single step of strict height descent gives bounded reduction -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff of_derivation)
open RationalMatrixAlgebra (matEq_refl)
open RationalStarAlgebraTraceForm (algMul)
open RationalColumnHeight (height)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n H v w i : PTm 1}
variable {R : PTm 1 → PTm 1 → Prop} {T : PTm 3} {U : PTm 1 → Prop} {D : PTm 2}

theorem UnitCongruence.reduction (h : UnitCongruence M x p R)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (test : UnitComparison M x p R T)
    (step : ∀ {v}, UnitColumn M x p v → lt H (height v p.d) ∈ theory M x →
      ∃ w, UnitColumn M x p w ∧ R w v ∧ lt (height w p.d) (height v p.d) ∈ theory M x) :
    UnitReduction M x p R H := by
  intro v a
  obtain ⟨w,b,r,least⟩ := h.minimum ord test a
  refine ⟨w,b,?_,r⟩
  rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (lt_or_le H (height w p.d)))
    with large | small
  · obtain ⟨u,z,s,lt⟩ := step b large
    ipra_derive [lt,bound := least z (h.trans z b a s r)]
    exact not_succ_le_self _ _ (le_trans lt bound)
  exact small

/-- Above the threshold, multiplication by some subgroup element lowers the height. -/
def UnitShortening (M : PRAModel) (x : M.V) (p : OrderProgram) (U : PTm 1 → Prop)
    (H : PTm 1) : Prop :=
  ∀ {v}, UnitColumn M x p v → lt H (height v p.d) ∈ theory M x →
    ∃ u, UnitColumn M x p u ∧ U u ∧
      lt (height (algMul p.E p.d u v) p.d) (height v p.d) ∈ theory M x

theorem UnitSubgroup.reduction (h : UnitSubgroup M x p U) (t : PeriodicAction M x p S n)
    (test : UnitMembership M x p U D) (step : UnitShortening M x p U H) :
    UnitReduction M x p (UnitCoset M x p U) H := by
  have c := h.congruence t
  apply c.reduction t.source (h.comparison t.source test)
  intro v a large
  obtain ⟨u,b,r,lt⟩ := step a large
  have z := b.mul a t.source
  refine ⟨_,z,c.symm a z ⟨u,b,r,?_⟩,lt⟩
  ipra_derive []
  exact matEq_refl _ _ _

#print axioms UnitCongruence.reduction
#print axioms UnitSubgroup.reduction

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
