import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitChange
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitRadius

/-! # Evaluating the orbit count in a smaller box

The definition uses only the algebra and cutoff data. To estimate
the count we can now choose any upper bound for the d-th root. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel pra_of_models)
open RationalAffineDeterminant (retained_basis retained_rect)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalStarAlgebraTraceForm (isRatAlg)

variable {M : PRAModel} {x : M.V} {E e d C t H R q : PTm 1}

theorem orbit_count_at (D : PTm 1)
    (alg : isRatAlg E e d ∈ theory M x) (basis : integerBasis E d ∈ theory M x)
    (ie : integerRect e d one ∈ theory M x) (hd : le one d ∈ theory M x)
    (ht : le t (pw R d) ∈ theory M x) (wide : le (C * R) H ∈ theory M x) :
    (orbitCount E e d D C t ≐ wordCount E e d D C t H) ∈ theory M x :=
  change_radius_at D alg basis ie hd (ipra_fact [hd] => cutoff_self t hd)
    (of_derivation .nil (le_refl _)) ht wide

theorem orbit_count (E e d D C t H R : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all (isRatAlg E e d ⟶ integerBasis E d ⟶
      integerRect e d one ⟶ le one d ⟶ le t (pw R d) ⟶ le (C * R) H ⟶
      orbitCount E e d D C t ≐ wordCount E e d D C t H) := by
  refine pra_of_models (.all (.imp (retained_alg _ _ _) (.imp (retained_basis _ _)
    (.imp (retained_rect _ _ _) (.qf ⟨trivial,trivial,trivial,trivial⟩))))) fun M x => ?_
  have hx : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
  rw [hx]
  exact orbit_count_at (M := M) (x := x) (E := E) (e := e) (d := d) (C := C)
    (t := t) (H := H) (R := R) D

#print axioms orbit_count_at
#print axioms orbit_count

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
