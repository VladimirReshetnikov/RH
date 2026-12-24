import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormProgressions
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitCoarse
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRetainedAlgebra

/-! # Dilation of a translated box of selected columns

Scale both side and center by q and the norm cutoff by q^d.
The count scales by q^d up to the error from comparing the
fine grid with its zero residue class. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel pra_of_models)
open CloseExtrema (close)
open RationalAffineDeterminant (retained_basis retained_rect)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isRatAlg)

def orbitBoxCount (E e d D C t Z L : PTm 1) :=
  ap2 (sumF (orbitGrid E e d D C t Z L)) (pw L d) (var 0)

def orbitDilationBound (E e d D C t Z L q : PTm 1) :=
  close (pw q d * (d * (pw L (pred d) * orbitCost d D C)))
    (orbitBoxCount E e d D C (pw q d*t) (scaleMat (natCode q) Z d one) (L*q))
    (pw q d * orbitBoxCount E e d D C t Z L)

theorem orbit_dilation_at {M : PRAModel} {x : M.V} {E e d Z L q : PTm 1} (D C t : PTm 1)
    (alg : isRatAlg E e d ∈ theory M x) (basis : integerBasis E d ∈ theory M x)
    (ie : integerRect e d one ∈ theory M x) (hZ : integerRect Z d one ∈ theory M x)
    (hd : le one d ∈ theory M x) (hL : le one L ∈ theory M x) (hq : le one q ∈ theory M x) :
    orbitDilationBound E e d D C t Z L q ∈ theory M x := by
  have center := ipra_fact [hZ] => integer_scale q hZ
  have side := ipra_fact [hL,hq] => Common.one_le_mul _ _ hL hq
  exact (orbit_regular D C (pw q d*t) alg basis ie center hd side).scaled hL hq
    (orbit_at_zero D C t alg basis ie hZ hL hq)

theorem orbit_dilation (E e d D C t Z L q : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all (isRatAlg E e d ⟶ integerBasis E d ⟶
      integerRect e d one ⟶ integerRect Z d one ⟶ le one d ⟶ le one L ⟶ le one q ⟶
      orbitDilationBound E e d D C t Z L q) := by
  refine pra_of_models (.all (.imp (retained_alg _ _ _) (.imp (retained_basis _ _)
    (.imp (retained_rect _ _ _) (.imp (retained_rect _ _ _)
      (.qf ⟨trivial,trivial,trivial,trivial,trivial⟩)))))) fun M x => ?_
  have hx : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
  rw [hx]
  exact orbit_dilation_at (M := M) (x := x) (E := E) (e := e) (d := d)
    (Z := Z) (L := L) (q := q) D C t

#print axioms orbit_dilation_at
#print axioms orbit_dilation

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
