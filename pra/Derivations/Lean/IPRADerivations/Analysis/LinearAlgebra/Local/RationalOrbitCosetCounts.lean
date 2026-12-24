import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormProgressions
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetBalance
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitGrid
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRetainedAlgebra

/-! # Counting selected columns in one lattice coset

For c the absolute determinant of A, compare the full count in the
box of side Lc translated by −cZ with c times the count in Y modulo A.
Only the unrestricted test needs a variation bound. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel pra_of_models)
open RationalAffineDeterminant (retained_basis retained_rect)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixScaling (scaleMat)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isRatAlg)

def orbitCosetBound (E e d D C t A Z Y L : PTm 1) :=
  let c := weight A d
  RationalCosetCode.balanced (orbitGrid E e d D C t (scaleMat (natCode c) Z d one) (L*c))
    A Z Y d L (orbitCost d D C)

theorem orbit_coset_at {M : PRAModel} {x : M.V} {E e d A Z Y L : PTm 1} (D C t : PTm 1)
    (alg : isRatAlg E e d ∈ theory M x) (basis : integerBasis E d ∈ theory M x)
    (ie : integerRect e d one ∈ theory M x) (ia : integerMatrix A d ∈ theory M x)
    (hZ : integerRect Z d one ∈ theory M x) (iy : integerRect Y d one ∈ theory M x)
    (nz : nonzero (determinant A d) ∈ theory M x)
    (hd : le one d ∈ theory M x) (hL : le one L ∈ theory M x) :
    orbitCosetBound E e d D C t A Z Y L ∈ theory M x := by
  have center := ipra_fact [hZ] => integer_scale (weight A d) hZ
  have side := ipra_fact [hL,nz] => Common.one_le_mul _ _ hL nz
  exact RationalCosetCode.balance ia nz hd hZ iy hL (orbit_regular D C t alg basis ie center hd side)

theorem orbit_coset (E e d D C t A Z Y L : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all (isRatAlg E e d ⟶ integerBasis E d ⟶
      integerRect e d one ⟶ integerMatrix A d ⟶ integerRect Z d one ⟶ integerRect Y d one ⟶
      nonzero (determinant A d) ⟶ le one d ⟶ le one L ⟶ orbitCosetBound E e d D C t A Z Y L) := by
  refine pra_of_models (.all (.imp (retained_alg _ _ _) (.imp (retained_basis _ _)
    (.imp (retained_rect _ _ _) (.imp (retained_rect _ _ _) (.imp (retained_rect _ _ _)
      (.imp (retained_rect _ _ _) (.qf ⟨trivial,trivial,trivial,trivial,trivial⟩)))))))) fun M x => ?_
  have hx : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
  rw [hx]
  exact orbit_coset_at (M := M) (x := x) (E := E) (e := e) (d := d)
    (A := A) (Z := Z) (Y := Y) (L := L) D C t

#print axioms orbit_coset_at
#print axioms orbit_coset

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
