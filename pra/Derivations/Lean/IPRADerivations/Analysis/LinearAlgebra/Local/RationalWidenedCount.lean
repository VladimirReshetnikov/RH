import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitMaps
import IPRADerivations.Foundations.GeneratedModels.SupportBijection

/-! # The extra digits contribute no accepted words

The two programs are inverse on the tested supports. The finite
bijection theorem counts these supports at arbitrary model bounds. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel pra_of_models)
open GeneratedModels (sum_eq_of_bijection)
open BooleanBits (Bit)
open RationalAffineDeterminant (retained_basis retained_rect)
open RationalColumnSearch (radix centerColumn)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (isRatAlg)

variable {M : PRAModel} {x : M.V} {E e d D C t H A Z R : PTm 1}

theorem wordGrid_bit (E e d D C t H k : PTm 1) :
    Bit (inst2 (wordGrid E e d D C t H) k (var 0)) ∈ theory M x := by
  rw [wordGrid_at]
  exact of_derivation .nil (orbitBit_cases _ _ _ _ _ _ _)

theorem widened_count_at (D : PTm 1)
    (alg : isRatAlg E e d ∈ theory M x) (basis : integerBasis E d ∈ theory M x)
    (ie : integerRect e d one ∈ theory M x) (iz : integerRect Z d one ∈ theory M x)
    (ba : le (radix H) A ∈ theory M x) (ez : matEq Z (centerColumn d H) d one ∈ theory M x)
    (hd : le one d ∈ theory M x) (ht : le t (pw R d) ∈ theory M x)
    (wide : le (C * R) H ∈ theory M x) :
    (wordCount E e d D C t H ≐ orbitBoxCount E e d D C t Z A) ∈ theory M x := by
  refine sum_eq_of_bijection (widenOn d H A) (narrowOn Z d H A)
    (fun i _ => wordGrid_bit _ _ _ _ _ _ _ i) ?_ ?_ ?_
  · intro j _
    rw [orbitGrid_at]
    exact of_derivation .nil (orbitBit_cases _ _ _ _ _ _ _)
  · intro k hk h
    rw [wordGrid_at] at h
    simp only [widenOn_at,narrowOn_at,orbitGrid_at]
    exact ipra_fact [alg,basis,ie,iz,ba,ez,hk,h] => widen_accepted alg basis ie iz ba ez hk h
  · intro j hj h
    rw [orbitGrid_at] at h
    simp only [widenOn_at,narrowOn_at,wordGrid_at]
    exact ipra_fact [alg,basis,ie,iz,ba,ez,hd,hj,h,ht,wide] =>
      narrow_accepted alg basis ie iz ba ez hd hj h ht wide

theorem widened_count (E e d D C t H A Z R : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all (isRatAlg E e d ⟶ integerBasis E d ⟶
      integerRect e d one ⟶ integerRect Z d one ⟶ le (radix H) A ⟶
      matEq Z (centerColumn d H) d one ⟶ le one d ⟶ le t (pw R d) ⟶ le (C * R) H ⟶
      wordCount E e d D C t H ≐ orbitBoxCount E e d D C t Z A) := by
  refine pra_of_models (.all (.imp (retained_alg _ _ _) (.imp (retained_basis _ _)
    (.imp (retained_rect _ _ _) (.imp (retained_rect _ _ _) (.imp (.qf trivial)
      (.imp (retained_matEq _ _ _ _) (.qf ⟨trivial,trivial,trivial,trivial⟩)))))))) fun M x => ?_
  have hx : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
  rw [hx]
  exact widened_count_at (M := M) (x := x) (E := E) (e := e) (d := d) (C := C)
    (t := t) (H := H) (A := A) (Z := Z) (R := R) D

#print axioms wordGrid_bit
#print axioms widened_count_at
#print axioms widened_count

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
