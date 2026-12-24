import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitClassScore
import IPRADerivations.Foundations.ApproximateWitness

/-! # Every decidable unit class has a least-height representative -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff of_derivation)
open LeanProofs.IPRA.Foundations.ApproximateWitness (argmin argmin_minimal)
open RationalColumnHeight (subst_height)
open RationalColumnHeight (height)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n H v w i : PTm 1}
variable {R : PTm 1 → PTm 1 → Prop} {T : PTm 3}

/-- Every class has a least-height unit, by minimization in the box of the input. -/
theorem UnitCongruence.minimum (h : UnitCongruence M x p R)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (test : UnitComparison M x p R T)
    (a : UnitColumn M x p v) :
    ∃ w, UnitColumn M x p w ∧ R w v ∧
      ∀ {u}, UnitColumn M x p u → R u v → le (height w p.d) (height u p.d) ∈ theory M x := by
  let H := height v p.d
  let F := classScore p T v H
  let N := RationalColumnSearch.count p.d H
  obtain ⟨w,b,r,e⟩ := h.score_unit ord test a H (argmin F N (var 0))
  have small {u} (z : UnitColumn M x p u) (s : R u v) (hu : le (height u p.d) H ∈ theory M x) :
      le (height w p.d) (height u p.d) ∈ theory M x := by
    obtain ⟨i,hi,f⟩ := h.score_word ord test a z s hu
    ipra_derive [hi,e,f]
    exact le_congr e f (argmin_minimal F (le_of_lt hi))
  refine ⟨w,b,r,?_⟩
  intro u z s
  rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (lt_or_le H (height u p.d)))
    with large | hu
  · have hw := small a (h.refl a) (of_derivation .nil (le_refl H))
    exact ipra_fact [hw,large] => le_trans hw (le_of_lt large)
  exact small z s hu

#print axioms UnitCongruence.minimum

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
