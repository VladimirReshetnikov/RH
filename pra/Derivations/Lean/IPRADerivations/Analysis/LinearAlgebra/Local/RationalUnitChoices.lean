import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedClassUnit

/-! # Bounded tags and separated choices above a pair of fixed units -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (vecZero)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n h m k i j a b η θ : PTm 1}
variable {T : PTm 2} {W : PTm 3}

def unitChoice (W : PTm 3) (η θ a : PTm 1) :=
  inst3 W (pairT η θ) a (var 0)

/-- A change of generator carrying one orbit equation into another. -/
def UnitRelated (M : PRAModel) (x : M.V) (p : OrderProgram) (S w w' : PTm 1) : Prop :=
  ∃ v, integerRect v p.d one ∈ theory M x ∧ (norm p.E p.d v ≐ one) ∈ theory M x ∧
    matEq (algMul p.E p.d w' (matMul S v p.d p.d one)) (algMul p.E p.d w v)
      p.d one ∈ theory M x

structure UnitLink (M : PRAModel) (x : M.V) (p : OrderProgram) (S n η θ w : PTm 1) : Prop where
  integral : integerRect w p.d one ∈ theory M x
  live : neg (vecZero w p.d) ∈ theory M x
  link : matEq (algMul p.E p.d η (orbitProduct p.E p.e S p.d w n)) θ p.d one ∈ theory M x

/-- The arithmetic input for counting fixed classes. For two fixed
units of the same tag we require m choices, pairwise inequivalent
under changes of generator by a unit. -/
structure UnitChoices (M : PRAModel) (x : M.V) (p : OrderProgram)
    (S n h m : PTm 1) (T : PTm 2) (W : PTm 3) : Prop where
  bound : ∀ {η}, FixedUnit M x p S η → lt (inst2 T η (var 0)) h ∈ theory M x
  choose : ∀ {η θ a}, FixedUnit M x p S η → FixedUnit M x p S θ →
    (inst2 T θ (var 0) ≐ inst2 T η (var 0)) ∈ theory M x → lt a m ∈ theory M x →
    UnitLink M x p S n η θ (unitChoice W η θ a)
  separate : ∀ {η θ a b}, FixedUnit M x p S η → FixedUnit M x p S θ →
    (inst2 T θ (var 0) ≐ inst2 T η (var 0)) ∈ theory M x →
    lt a m ∈ theory M x → lt b m ∈ theory M x →
    UnitRelated M x p S (unitChoice W η θ a) (unitChoice W η θ b) → (a ≐ b) ∈ theory M x

theorem UnitChoices.positive (u : UnitChoices M x p S n h m T W) (e : FixedUnit M x p S η) :
    le one h ∈ theory M x := by
  ipra_derive [lt := u.bound e]
  exact le_trans (Common.one_le_succ _) lt

#print axioms UnitChoices.positive

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
