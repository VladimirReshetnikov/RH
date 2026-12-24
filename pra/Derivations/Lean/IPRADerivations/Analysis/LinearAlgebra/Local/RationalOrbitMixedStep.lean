import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitMixedBound
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMixedPowerBlock

/-! # Preserving the height bound on adding one mixed block -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory cutBox flatEntry cellBox mem_and_iff
  cutBox_weight_succ)
open LeanProofs.IPRA.Foundations.QuotientCoordinates (bounds)
open RationalStarAlgebraTraceForm (algMul)
open LeanProofs.IPRA.RectangularSums (boxSum)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {A : PTm 3}
variable {S n q a B k : PTm 1}

/-- Only factors occurring with nonzero exponent need a mixed product bound. -/
def MixedCells (M : PRAModel) (x : M.V) (p : OrderProgram) (S n q : PTm 1) (V : PTm 2)
    (a B : PTm 1) (A : PTm 3) : Prop :=
  ∀ i j, lt i n ∈ theory M x → lt j q ∈ theory M x →
    (inst3 A i j (var 0) ≐ zero) ∈ theory M x ∨
      le (unitSize p.d p.D (algMul p.E p.d a (orbitValue p S n q V (cellBox i j)))) B ∈ theory M x

theorem SeedUnits.mixed_step (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n)
    (c : UnitColumn M x p a) (mix : MixedCells M x p S n q V a B A)
    (hk : lt k (n * q) ∈ theory M x)
    (ih : mixedBound p.E p.e p.d p.D a B (orbitValue p S n q V (cutBox A q k))
      (boxSum (cutBox A q k) n q (var 0)) ∈ theory M x) :
    mixedBound p.E p.e p.d p.D a B (orbitValue p S n q V (cutBox A q (succ k)))
      (boxSum (cutBox A q (succ k)) n q (var 0)) ∈ theory M x := by
  obtain ⟨hi,hj⟩ := mem_and_iff.mp (ipra_fact [hk] => bounds n q k hk)
  let N := boxSum (cutBox A q k) n q (var 0)
  let r := flatEntry A q k
  have w := t.orbitMonomial_unit (cellBox (quo k q) (rem k q)) n u
  have z := t.orbitMonomial_unit (cutBox A q k) n u
  have eq := c.pow_mul_congr (t.orbitMonomial_unit _ n u) (w.pow_mul z t.source r)
    t.source (boxSum (cutBox A q (succ k)) n q (var 0)) (t.cut_value_succ V A q k)
  apply (mixedBound_iff eq (cutBox_weight_succ A hk)).mpr
  ipra_derive [ih,block := c.mixed_block w z t.source N r (mix _ _ hi hj)]
  unfold mixedBound at ih ⊢
  refine le_congr (.eqRefl _) ?_ (le_trans block (mul_le_mul_left (pw B r) ih))
  exact (mul_assoc _ _ _).eqSymm.eqTrans
    (congrMul ((mul_comm _ _).eqTrans (pw_add B N r).eqSymm) (.eqRefl _))

#print axioms SeedUnits.mixed_step

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
