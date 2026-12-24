import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitLinkProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitRelationCancel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitChoiceProduct

/-! # Reuse a single list of orbit-product-one representatives for every tag -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalStarAlgebraTraceForm (subst_algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram}
variable {S n h m η θ a b v w w' : PTm 1} {T U V : PTm 2}

/-- One solution for each pair of fixed units with the same tag. -/
structure UnitTags (M : PRAModel) (x : M.V) (p : OrderProgram)
    (S n h : PTm 1) (T U : PTm 2) : Prop where
  bound : ∀ {η}, FixedUnit M x p S η → lt (inst2 T η (var 0)) h ∈ theory M x
  link : ∀ {η θ}, FixedUnit M x p S η → FixedUnit M x p S θ →
    (inst2 T θ (var 0) ≐ inst2 T η (var 0)) ∈ theory M x →
    UnitLink M x p S n η θ (inst2 U (pairT η θ) (var 0))

/-- A single list of orbit-product-one columns separated modulo unit coboundaries. -/
structure UnitRepresentatives (M : PRAModel) (x : M.V) (p : OrderProgram)
    (S n m : PTm 1) (V : PTm 2) : Prop where
  link : ∀ {a}, lt a m ∈ theory M x → UnitLink M x p S n p.e p.e (inst2 V a (var 0))
  separate : ∀ {a b}, lt a m ∈ theory M x → lt b m ∈ theory M x →
    UnitRelated M x p S (inst2 V a (var 0)) (inst2 V b (var 0)) → (a ≐ b) ∈ theory M x

theorem UnitTags.choices (tags : UnitTags M x p S n h T U)
    (t : PeriodicAction M x p S n) (reps : UnitRepresentatives M x p S n m V) :
    UnitChoices M x p S n h m T (unitShift p U V) := by
  refine ⟨tags.bound,?_,?_⟩
  · intro η θ a e z eq ha
    rw [unitChoice_shift]
    exact (tags.link e z eq).mul t (reps.link ha)
  · intro η θ a b e z eq ha hb related
    rw [unitChoice_shift,unitChoice_shift] at related
    exact reps.separate ha hb (related.cancel t (tags.link e z eq).live)

#print axioms UnitTags.choices

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
