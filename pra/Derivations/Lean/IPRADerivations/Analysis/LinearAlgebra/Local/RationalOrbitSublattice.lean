import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitIncreasing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitPartition
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitSurface

/-! # Orbit counts in a coset at a rescaled cutoff

Take c to be the lattice index. At norm threshold cv, a single
coset has the same main term as the full count at threshold v.
The error coefficient works uniformly for all indices c ≤ B. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel pra_of_models)
open RationalAffineDeterminant (retained_basis retained_rect)
open CloseExtrema (close)
open IntegerRoot (root)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalStarAlgebraTraceForm (isRatAlg)
open LatticeCount (surface box_surface)
open RationalColumnSearch (radix)
open RationalCosetCode (blockError)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralAdjugate (weight)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {M : PRAModel} {x : M.V} {E e d v A Y B : PTm 1}

def cosetSurface (d D C B : PTm 1) := pw B (pred d) * orbitSurface d D C

def rescaledCount (E e d D C v A Y : PTm 1) :=
  orbitCosetCount E e d D C (weight A d * v) A Y (C * succ (root v d))

theorem block_surface {Γ : List (Fm PTm 1)} (D C : PTm 1)
    (hd : Γ ⊢[PRAAx] le one d) (hv : Γ ⊢[PRAAx] le one v)
    (cap : Γ ⊢[PRAAx] le (weight A d) B) :
    Γ ⊢[PRAAx] le (blockError A d (radix (C * succ (root v d))) (orbitCost d D C))
      (cosetSurface d D C B * surface v d) :=
  le_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm
    (Common.mul_le_mul (pw_le_pw (pred d) cap) (box_surface C (orbitCost d D C) hv hd))

theorem orbit_sublattice (D C : PTm 1)
    (alg : isRatAlg E e d ∈ theory M x) (basis : integerBasis E d ∈ theory M x)
    (ie : integerRect e d one ∈ theory M x) (ia : integerMatrix A d ∈ theory M x)
    (iy : integerRect Y d one ∈ theory M x) (nz : nonzero (determinant A d) ∈ theory M x)
    (hd : le one d ∈ theory M x) (hv : le one v ∈ theory M x)
    (cap : le (weight A d) B ∈ theory M x) :
    LatticeCount.scaledSublattice M x (orbitCount E e d D C) d v (orbitSurface d D C)
      (cosetSurface d D C B * surface v d) (rescaledCount E e d D C v A Y) := by
  have pos := ipra_fact [nz,hv] => Common.one_le_mul (weight A d) v nz hv
  have fit := ipra_fact [nz,hd] => LatticeCount.scaled_cutoff (c := weight A d) v nz hd
  have budget := ipra_fact [hd,hv,cap] => block_surface D C hd hv cap
  exact ⟨weight A d,nz,orbit_dilation_error D C alg basis ie hd pos,
    orbit_partition_le D alg basis ie ia iy nz hd fit
      (of_derivation .nil (scaled_radius C (succ (root v d)) (weight A d))) budget⟩

def rescaledBound (E e d D C v A Y B : PTm 1) :=
  let K := orbitSurface d D C
  close ((K + K * pw two (pred d) + cosetSurface d D C B) * surface v d)
    (rescaledCount E e d D C v A Y) (orbitCount E e d D C v)

theorem rescaled_discrepancy (D C : PTm 1)
    (alg : isRatAlg E e d ∈ theory M x) (basis : integerBasis E d ∈ theory M x)
    (ie : integerRect e d one ∈ theory M x) (ia : integerMatrix A d ∈ theory M x)
    (iy : integerRect Y d one ∈ theory M x) (nz : nonzero (determinant A d) ∈ theory M x)
    (hd : le one d ∈ theory M x) (hv : le one v ∈ theory M x)
    (cap : le (weight A d) B ∈ theory M x) :
    rescaledBound E e d D C v A Y B ∈ theory M x :=
  (orbit_sublattice D C alg basis ie ia iy nz hd hv cap).bound
    (orbit_dilation_error D C alg basis ie hd hv) (orbit_increasing D C alg basis ie hd) hd hv

theorem rescaled_discrepancy_closed (E e d D C v A Y B : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all (isRatAlg E e d ⟶ integerBasis E d ⟶
      integerRect e d one ⟶ integerMatrix A d ⟶ integerRect Y d one ⟶
      nonzero (determinant A d) ⟶ le one d ⟶ le one v ⟶ le (weight A d) B ⟶
      rescaledBound E e d D C v A Y B) := by
  refine pra_of_models (.all (.imp (retained_alg _ _ _) (.imp (retained_basis _ _)
    (.imp (retained_rect _ _ _) (.imp (retained_rect _ _ _) (.imp (retained_rect _ _ _)
      (.qf ⟨trivial,trivial,trivial,trivial,trivial,trivial⟩))))))) fun M x => ?_
  have hx : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
  rw [hx]
  exact rescaled_discrepancy (M := M) (x := x) (E := E) (e := e) (d := d)
    (v := v) (A := A) (Y := Y) (B := B) D C

#print axioms block_surface
#print axioms orbit_sublattice
#print axioms rescaled_discrepancy
#print axioms rescaled_discrepancy_closed

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
