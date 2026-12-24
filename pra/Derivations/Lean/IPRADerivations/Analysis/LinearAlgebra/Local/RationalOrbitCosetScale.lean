import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitCosetCounts
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitLarger

/-! # Comparing the orbit count with a single coset

The enlarged box has side c(2H+1) and center cH in each coordinate,
where c is the absolute determinant of the lattice basis. If cH covers
the required radius, the unrestricted count equals the orbit count. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel pra_of_models)
open CloseExtrema (close)
open RationalAffineDeterminant (retained_basis retained_rect)
open RationalColumnSearch (radix centerColumn)
open RationalCosetCode (boxSum blockError)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixScaling (scaleMat)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isRatAlg)

def orbitCosetCount (E e d D C t A Y H : PTm 1) :=
  let c := weight A d
  let Z := centerColumn d H
  let L := radix H
  let F := orbitGrid E e d D C t (scaleMat (natCode c) Z d one) (L*c)
  boxSum (RationalCosetCode.restrict F A Z Y d L) A d L

def orbitCosetScale (E e d D C t A Y H : PTm 1) :=
  close (weight A d * blockError A d (radix H) (orbitCost d D C))
    (orbitCount E e d D C t) (weight A d * orbitCosetCount E e d D C t A Y H)

theorem orbit_coset_scale_at {M : PRAModel} {x : M.V} {E e d C t A Y H R : PTm 1} (D : PTm 1)
    (alg : isRatAlg E e d ∈ theory M x) (basis : integerBasis E d ∈ theory M x)
    (ie : integerRect e d one ∈ theory M x) (ia : integerMatrix A d ∈ theory M x)
    (iy : integerRect Y d one ∈ theory M x) (nz : nonzero (determinant A d) ∈ theory M x)
    (hd : le one d ∈ theory M x) (ht : le t (pw R d) ∈ theory M x)
    (wide : le (C * R) (weight A d * H) ∈ theory M x) :
    orbitCosetScale E e d D C t A Y H ∈ theory M x := by
  have full := larger_count_at (q := weight A d) D alg basis ie hd nz ht wide
  have bound := orbit_coset_at (Z := centerColumn d H) (L := radix H) D C t alg basis ie ia
    (center_integer d H) iy nz hd (of_derivation .nil (Common.one_le_succ (two*H)))
  ipra_derive [full,bound]
  exact .andI (le_congr full.eqSymm (.eqRefl _) bound.andE₁)
    (le_congr (.eqRefl _) (congrAdd full.eqSymm (.eqRefl _)) bound.andE₂)

theorem orbit_coset_scale (E e d D C t A Y H R : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all (isRatAlg E e d ⟶ integerBasis E d ⟶
      integerRect e d one ⟶ integerMatrix A d ⟶ integerRect Y d one ⟶
      nonzero (determinant A d) ⟶ le one d ⟶ le t (pw R d) ⟶
      le (C * R) (weight A d * H) ⟶ orbitCosetScale E e d D C t A Y H) := by
  refine pra_of_models (.all (.imp (retained_alg _ _ _) (.imp (retained_basis _ _)
    (.imp (retained_rect _ _ _) (.imp (retained_rect _ _ _) (.imp (retained_rect _ _ _)
      (.qf ⟨trivial,trivial,trivial,trivial,trivial,trivial⟩))))))) fun M x => ?_
  have hx : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
  rw [hx]
  exact orbit_coset_scale_at (M := M) (x := x) (E := E) (e := e) (d := d)
    (C := C) (t := t) (A := A) (Y := Y) (H := H) (R := R) D

#print axioms orbit_coset_scale_at
#print axioms orbit_coset_scale

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
