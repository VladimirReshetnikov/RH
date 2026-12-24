import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitRecenter
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalWidenedCount

/-! # Independence of the centered box radius

The two radii may use different upper bounds for the d-th root
of the norm cutoff. Neither radius needs to dominate the other. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel pra_of_models)
open RationalAffineDeterminant (retained_basis retained_rect)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalStarAlgebraTraceForm (isRatAlg)
open GeneratedModels (sum_eq_of_bijection supportInverse)
open RationalColumnSearch (count)

variable {M : PRAModel} {x : M.V} {E e d C t H J R S : PTm 1}

theorem recenter_support (D H : PTm 1)
    (alg : isRatAlg E e d ∈ theory M x) (basis : integerBasis E d ∈ theory M x)
    (ie : integerRect e d one ∈ theory M x) (hd : le one d ∈ theory M x)
    (ht : le t (pw S d) ∈ theory M x) (wide : le (C * S) J ∈ theory M x) :
    supportInverse M x (recenterOn d H J) (recenterOn d J H)
      (wordGrid E e d D C t H) (wordGrid E e d D C t J) (count d H) (count d J) (var 0) := by
  intro k hk h
  rw [wordGrid_at] at h
  simp only [recenterOn_at,wordGrid_at]
  exact ipra_fact [alg,basis,ie,hd,hk,h,ht,wide] =>
    recenter_accepted alg basis ie hd hk h ht wide

theorem change_radius_at (D : PTm 1)
    (alg : isRatAlg E e d ∈ theory M x) (basis : integerBasis E d ∈ theory M x)
    (ie : integerRect e d one ∈ theory M x) (hd : le one d ∈ theory M x)
    (hr : le t (pw R d) ∈ theory M x) (wh : le (C * R) H ∈ theory M x)
    (hs : le t (pw S d) ∈ theory M x) (wj : le (C * S) J ∈ theory M x) :
    (wordCount E e d D C t H ≐ wordCount E e d D C t J) ∈ theory M x :=
  sum_eq_of_bijection (recenterOn d H J) (recenterOn d J H)
    (fun i _ => wordGrid_bit _ _ _ _ _ _ _ i) (fun j _ => wordGrid_bit _ _ _ _ _ _ _ j)
    (recenter_support D H alg basis ie hd hs wj) (recenter_support D J alg basis ie hd hr wh)

theorem change_radius (E e d D C t H J R S : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all (isRatAlg E e d ⟶ integerBasis E d ⟶
      integerRect e d one ⟶ le one d ⟶ le t (pw R d) ⟶ le (C * R) H ⟶
      le t (pw S d) ⟶ le (C * S) J ⟶ wordCount E e d D C t H ≐ wordCount E e d D C t J) := by
  refine pra_of_models (.all (.imp (retained_alg _ _ _) (.imp (retained_basis _ _)
    (.imp (retained_rect _ _ _) (.qf ⟨trivial,trivial,trivial,trivial,trivial,trivial⟩))))) fun M x => ?_
  have hx : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
  rw [hx]
  exact change_radius_at (M := M) (x := x) (E := E) (e := e) (d := d) (C := C)
    (t := t) (H := H) (J := J) (R := R) (S := S) D

#print axioms recenter_support
#print axioms change_radius_at
#print axioms change_radius

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
