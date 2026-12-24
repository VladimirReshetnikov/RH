import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedUnitImage
import IPRADerivations.Algebra.FiniteAlgebra.TranslationPowerDifference
import IPRADerivations.Algebra.FiniteAlgebra.TranslationPowerMembership

/-! # Fixed lifts separate the powers used in the unit index bound -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read NormCycle Shifts)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n g v w u i j : PTm 1}
variable {R : TranslationTable} {F G H J π U V Z K : PTm 2}

/-- Among the first n powers, only the identity has a fixed lift. -/
def FixedPowerGap (M : PRAModel) (x : M.V) (p : OrderProgram) (S n : PTm 1) (π J : PTm 2) :
    Prop :=
  ∀ {i}, lt i n ∈ theory M x → FixedImage M x p S π (read J i) → (i ≐ zero) ∈ theory M x

theorem UnitProjection.shifts (d : UnitProjection M x p S n R F G π Z) (t : PeriodicAction M x p S n)
    (h : NormCycle M x R F J g n) (gap : FixedPowerGap M x p S n π J)
    (fix : (read G g ≐ R.e) ∈ theory M x) :
    Shifts M x R F G (R.extension F J) J (n * R.size) n := by
  have l := d.group
  have f := d.product
  refine ⟨fun {i} _ => h.into i,fun {i} _ => h.toPowers.in_kernel l d.difference h.valid fix i,
    fun ht => h.member l f ht,fun hu => h.contains l f hu,?_⟩
  intro i j u v hi hj hu hv eq
  refine h.separate l f ?_ hi hj hu hv eq
  intro k a b hk ha hb e
  exact gap hk ((d.norm_image t hb).factor (d.norm_image t ha) d t (h.into k) e)

#print axioms UnitProjection.shifts

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
