import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BoxSurface
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.SurfaceDilationScaling
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitScaling

/-! # Dilation error of the selected count at the integer root

The coefficient depends only on the degree, the structure and
balance bounds. Neither the threshold nor the multiplier enters it. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open CloseExtrema (close_mono)
open IntegerRoot (root bounds)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalStarAlgebraTraceForm (isRatAlg)
open LatticeCount (boxCost surface box_surface)

def orbitSurface (d D C : PTm 1) := boxCost d C (orbitCost d D C)

theorem orbit_dilation_error {M : PRAModel} {x : M.V} {E e d v : PTm 1} (D C : PTm 1)
    (alg : isRatAlg E e d ∈ theory M x) (basis : integerBasis E d ∈ theory M x)
    (ie : integerRect e d one ∈ theory M x) (hd : le one d ∈ theory M x)
    (hv : le one v ∈ theory M x) :
    LatticeCount.dilationError M x (orbitCount E e d D C) d v (orbitSurface d D C * surface v d) := by
  intro j hj
  have fit := ipra_fact [hd] => le_of_lt (bounds v hd).andE₂
  ipra_derive [bound := orbit_scale_at D (C := C) alg basis ie hd hj fit,hv,hd]
  exact close_mono bound (mul_le_mul_left (pw j d) (box_surface C (orbitCost d D C) hv hd))

#print axioms orbit_dilation_error

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
