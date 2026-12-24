import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitCosetScale
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.SurfaceDilationScaling

/-! # Partition of the orbit count by lattice cosets

Keep the arithmetic program for the size of each coset. This supplies
the individual estimates needed when grouping ideal classes. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel)
open CloseExtrema (close close_mono)
open RationalColumnSearch (radix)
open RationalCosetCode (blockError)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isRatAlg)

variable {M : PRAModel} {x : M.V} {E e d C t A Y H R J : PTm 1}

theorem orbit_partition (D : PTm 1)
    (alg : isRatAlg E e d ∈ theory M x) (basis : integerBasis E d ∈ theory M x)
    (ie : integerRect e d one ∈ theory M x) (ia : integerMatrix A d ∈ theory M x)
    (iy : integerRect Y d one ∈ theory M x) (nz : nonzero (determinant A d) ∈ theory M x)
    (hd : le one d ∈ theory M x) (ht : le t (pw R d) ∈ theory M x)
    (wide : le (C * R) (weight A d * H) ∈ theory M x) :
    LatticeCount.partition M x (weight A d) (orbitCount E e d D C t)
      (fun u => close (blockError A d (radix H) (orbitCost d D C)) u
        (orbitCosetCount E e d D C t A Y H) ∈ theory M x) := by
  have full := larger_count_at (q := weight A d) D alg basis ie hd nz ht wide
  have iz := center_integer (M := M) (x := x) d H
  have hL : le one (radix H) ∈ theory M x := of_derivation .nil (Common.one_le_succ (two*H))
  have center := ipra_fact [iz] => integer_scale (weight A d) iz
  have side := ipra_fact [hL,nz] => Common.one_le_mul _ _ hL nz
  obtain ⟨f,y,total,rows⟩ := RationalCosetCode.partition ia nz hd iz iy hL
    (orbit_regular D C t alg basis ie center hd side)
  exact ⟨f,y,ipra_fact [full,total] => full.eqTrans total,rows⟩

theorem orbit_partition_le (D : PTm 1)
    (alg : isRatAlg E e d ∈ theory M x) (basis : integerBasis E d ∈ theory M x)
    (ie : integerRect e d one ∈ theory M x) (ia : integerMatrix A d ∈ theory M x)
    (iy : integerRect Y d one ∈ theory M x) (nz : nonzero (determinant A d) ∈ theory M x)
    (hd : le one d ∈ theory M x) (ht : le t (pw R d) ∈ theory M x)
    (wide : le (C * R) (weight A d * H) ∈ theory M x)
    (bound : le (blockError A d (radix H) (orbitCost d D C)) J ∈ theory M x) :
    LatticeCount.partition M x (weight A d) (orbitCount E e d D C t)
      (fun u => close J u (orbitCosetCount E e d D C t A Y H) ∈ theory M x) := by
  obtain ⟨f,y,total,rows⟩ := orbit_partition D alg basis ie ia iy nz hd ht wide
  exact ⟨f,y,total,fun i hi => ipra_fact [row := rows i hi,bound] => close_mono row bound⟩

#print axioms orbit_partition
#print axioms orbit_partition_le

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
