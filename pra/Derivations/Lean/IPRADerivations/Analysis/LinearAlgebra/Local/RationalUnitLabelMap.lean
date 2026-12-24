import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitLabels
import IPRADerivations.Core.Chain

/-! # Descend a multiplicative map of units to the labels -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read Hom)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n L i j v w u : PTm 1}
variable {π Z A : PTm 2}

/-- The endomorphism on labels can be computed on the chosen representatives,
even for inputs given by other columns in the same class. -/
theorem UnitLabels.induced (d : UnitLabels M x p L π Z)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (W : PTm 1 → PTm 1)
    (row : ∀ i, read A i = read π (W (read Z i)))
    (into : ∀ {v}, UnitColumn M x p v → UnitColumn M x p (W v))
    (stable : ∀ {v w}, UnitColumn M x p v → UnitColumn M x p w →
      (read π v ≐ read π w) ∈ theory M x → (read π (W v) ≐ read π (W w)) ∈ theory M x)
    (mul : ∀ v w, matEq (W (algMul p.E p.d v w)) (algMul p.E p.d (W v) (W w)) p.d one ∈
      theory M x) :
    Hom M x (unitTable p L π Z) A ∧
      ∀ {v}, UnitColumn M x p v → (read A (read π v) ≐ read π (W v)) ∈ theory M x := by
  have proj {v} (a : UnitColumn M x p v) :
      (read A (read π v) ≐ read π (W v)) ∈ theory M x := by
    rw [row]
    obtain ⟨b,e⟩ := d.lift (d.into a)
    exact stable b a e
  refine ⟨⟨?_,?_⟩,proj⟩
  · intro i hi
    rw [row]
    exact d.into (into (d.lift hi).1)
  intro i j hi hj
  have a := (d.lift hi).1
  have b := (d.lift hj).1
  have ab := a.mul b ord
  have h := d.congr (into ab) ((into a).mul (into b) ord) (mul _ _)
  rw [unitTable_at, row i, row j]
  ipra_derive [e := proj ab,h,m := d.map (into a) (into b)]
  exact ipra_chain [e,h,m]

#print axioms UnitLabels.induced

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
