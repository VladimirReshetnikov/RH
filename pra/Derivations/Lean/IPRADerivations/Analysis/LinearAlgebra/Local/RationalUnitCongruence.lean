import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitColumn
import IPRADerivations.Foundations.GeneratedModels.FirstCoverRange

/-! # Multiplicative congruences on units with bounded representatives -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Matches)
open RationalMatrixAlgebra (matEq matEq_refl matMul)
open RationalStarAlgebraTraceForm (algMul)
open RationalColumnHeight (height)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n H v w i : PTm 1}
variable {R : PTm 1 → PTm 1 → Prop} {T : PTm 3}

/-- A relation on units that respects column equality and multiplication. -/
structure UnitCongruence (M : PRAModel) (x : M.V) (p : OrderProgram)
    (R : PTm 1 → PTm 1 → Prop) : Prop where
  congr : ∀ {v w}, UnitColumn M x p v → UnitColumn M x p w →
    matEq v w p.d one ∈ theory M x → R v w
  symm : ∀ {v w}, UnitColumn M x p v → UnitColumn M x p w → R v w → R w v
  trans : ∀ {u v w}, UnitColumn M x p u → UnitColumn M x p v → UnitColumn M x p w →
    R u v → R v w → R u w
  mul : ∀ {v v' w w'}, UnitColumn M x p v → UnitColumn M x p v' → UnitColumn M x p w →
    UnitColumn M x p w' → R v v' → R w w' → R (algMul p.E p.d v w) (algMul p.E p.d v' w')

theorem UnitCongruence.refl (h : UnitCongruence M x p R) (a : UnitColumn M x p v) : R v v := by
  apply h.congr a a
  ipra_derive []
  exact matEq_refl _ _ _

def UnitComparison (M : PRAModel) (x : M.V) (p : OrderProgram)
    (R : PTm 1 → PTm 1 → Prop) (T : PTm 3) : Prop :=
  ∀ {v w}, UnitColumn M x p v → UnitColumn M x p w →
    (Matches M x T (var 0) v w ↔ R v w)

/-- A bounded representative exists. No reduction program is needed. -/
def UnitReduction (M : PRAModel) (x : M.V) (p : OrderProgram)
    (R : PTm 1 → PTm 1 → Prop) (H : PTm 1) : Prop :=
  ∀ {v}, UnitColumn M x p v →
    ∃ w, UnitColumn M x p w ∧ le (height w p.d) H ∈ theory M x ∧ R w v

def StableCongruence (M : PRAModel) (x : M.V) (p : OrderProgram)
    (S : PTm 1) (R : PTm 1 → PTm 1 → Prop) : Prop :=
  ∀ {v w}, UnitColumn M x p v → UnitColumn M x p w → R v w →
    R (matMul S v p.d p.d one) (matMul S w p.d p.d one)

#print axioms UnitCongruence.refl

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
