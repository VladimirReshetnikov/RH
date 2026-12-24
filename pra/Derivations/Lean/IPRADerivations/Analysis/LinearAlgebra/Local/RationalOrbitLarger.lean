import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCenterDilation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitCount

/-! # Evaluating the orbit count on a dilated grid

The asymmetric box has q−1 extra positions at its upper end
in each coordinate. They contribute nothing when radius qH
already contains the cutoff. -/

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
open RationalColumnSearch (radix centerColumn radix_dilation center_dilation)
open RationalImageTransport (integer_scale)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

variable {M : PRAModel} {x : M.V} {E e d C t H R q : PTm 1}

def largerCount (E e d D C t H q : PTm 1) :=
  orbitBoxCount E e d D C t (scaleMat (natCode q) (centerColumn d H) d one) (radix H*q)

theorem center_integer (d H : PTm 1) :
    integerRect (centerColumn d H) d one ∈ theory M x :=
  of_derivation .nil (RationalDigitColumns.integer _ _ _)

theorem larger_count_at (D : PTm 1)
    (alg : isRatAlg E e d ∈ theory M x) (basis : integerBasis E d ∈ theory M x)
    (ie : integerRect e d one ∈ theory M x) (hd : le one d ∈ theory M x)
    (hq : le one q ∈ theory M x) (ht : le t (pw R d) ∈ theory M x)
    (wide : le (C * R) (q*H) ∈ theory M x) :
    (orbitCount E e d D C t ≐ largerCount E e d D C t H q) ∈ theory M x := by
  have iz := ipra_fact [ic := center_integer (M := M) (x := x) d H] => integer_scale q ic
  have ba := ipra_fact [hq] => radix_dilation H hq
  have small := orbit_count_at D alg basis ie hd ht wide
  have more := widened_count_at D alg basis ie iz ba (of_derivation .nil (center_dilation d H q))
    hd ht wide
  exact ipra_fact [small,more] => small.eqTrans more

theorem larger_count (E e d D C t H R q : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all (isRatAlg E e d ⟶ integerBasis E d ⟶
      integerRect e d one ⟶ le one d ⟶ le one q ⟶ le t (pw R d) ⟶ le (C * R) (q*H) ⟶
      orbitCount E e d D C t ≐ largerCount E e d D C t H q) := by
  refine pra_of_models (.all (.imp (retained_alg _ _ _) (.imp (retained_basis _ _)
    (.imp (retained_rect _ _ _) (.qf ⟨trivial,trivial,trivial,trivial,trivial⟩))))) fun M x => ?_
  have hx : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
  rw [hx]
  exact larger_count_at (M := M) (x := x) (E := E) (e := e) (d := d) (C := C)
    (t := t) (H := H) (R := R) (q := q) D

#print axioms center_integer
#print axioms larger_count_at
#print axioms larger_count

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
