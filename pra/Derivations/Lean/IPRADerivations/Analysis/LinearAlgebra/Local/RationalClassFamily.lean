import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassSurface

/-! # Equal numbers of active class blocks share a surface bound

Use the class address limit to choose a positive coefficient before
choosing the threshold, the class masks or the table cutoff. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalGaugeMinimum (balanceBound)

def classSurfaceCost (e d D : PTm 1) :=
  let C := balanceBound d D e
  let A := orbitSurface d D C
  let J := cosetSurface d D C (classBound d D)
  succ (two * classLimit d D * (A + A * pw two (pred d) + J))

theorem class_surface_pos {Γ : List (Fm PTm 1)} (e d D : PTm 1) :
    Γ ⊢[PRAAx] le one (classSurfaceCost e d D) :=
  Common.one_le_succ _

variable {M : PRAModel} {x : M.V} {E e d D t h : PTm 1} {P : PTm 1 → Prop}

theorem class_family (ord : orderData E e d D ∈ theory M x) (ht : le one t ∈ theory M x)
    (cap : le h (classLimit d D) ∈ theory M x)
    (blocks : ∀ V, P V → LatticeCount.partition M x h V (fun w =>
      ∃ i, (classBit E e d D i ≐ one) ∈ theory M x ∧
        (w ≐ inst2 flatBlock i (flatBlockData E e d D t)) ∈ theory M x)) :
    LatticeCount.scaledFamily M x d t (classSurfaceCost e d D) P := by
  let C := balanceBound d D e
  let A := orbitSurface d D C
  let J := cosetSurface d D C (classBound d D)
  have alg := ipra_fact [ord] => ord.andE₁.andE₁.andE₁
  have basis := ipra_fact [ord] => ord.andE₂.andE₁
  have ie := ipra_fact [ord] => ord.andE₂.andE₂.andE₁
  have hd := ipra_fact [ord] => ord.andE₂.andE₂.andE₂.andE₂
  refine ⟨orbitCount E e d D C,A,A,J,h,orbit_increasing D C alg basis ie hd,?_,
    orbit_dilation_error D C alg basis ie hd ht,?_⟩
  · ipra_derive [cap]
    exact le_trans (mul_le_mul_right _ (mul_le_mul_left two cap)) (le_succ_self _)
  · intro V hv
    obtain ⟨f,y,total,rows⟩ := blocks V hv
    refine ⟨f,y,total,?_⟩
    intro k hk
    obtain ⟨i,on,eq⟩ := rows k hk
    exact (class_surface ord ht on).congr (ipra_fact [eq] => eq.eqSymm)

#print axioms class_surface_pos
#print axioms class_family

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
