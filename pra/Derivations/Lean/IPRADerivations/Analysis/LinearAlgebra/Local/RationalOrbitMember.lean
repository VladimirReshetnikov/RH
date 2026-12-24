import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitCosetScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeMembership

/-! # Counting selected columns in a lattice

The zero coset filter compares the label of the zero column with
the label of the grid point. Lattice membership uses the same
equality in the opposite order. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open BooleanBits (Bit band_bit left_of_band right_of_band)
open BoundedFormulas (and_both)
open RationalBlockTriangular (zeroMat)
open RationalColumnSearch (radix centerColumn gridPoint)
open RationalCosetCode (code latticeMem restrict_at)
open RationalIntegralAdjugate (weight)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

def memberGrid (E e d D C t A H : PTm 1) : PTm 2 :=
  let c := weight A d
  let Z := centerColumn d H
  let L := radix H
  let F := orbitGrid E e d D C t (scaleMat (natCode c) Z d one) (L*c)
  RationalCosetCode.restrict F A Z (zeroMat d one) d L

theorem orbitCosetCount_zero (E e d D C t A H : PTm 1) :
    orbitCosetCount E e d D C t A (zeroMat d one) H =
      ap2 (sumF (memberGrid E e d D C t A H)) (pw (radix H * weight A d) d) (var 0) := rfl

theorem memberGrid_at (E e d D C t A H k : PTm 1) :
    let Z := scaleMat (natCode (weight A d)) (centerColumn d H) d one
    let X := gridPoint Z d (radix H * weight A d) k
    inst2 (memberGrid E e d D C t A H) k (var 0) =
      eqb (code A d (zeroMat d one)) (code A d X) * orbitBit E e d D C t X := by
  simp only [memberGrid,restrict_at,orbitGrid_at,RationalCosetCode.point,gridPoint]

variable {Γ : List (Fm PTm 1)}

theorem memberGrid_cases (E e d D C t A H k : PTm 1) :
    Γ ⊢[PRAAx] Bit (inst2 (memberGrid E e d D C t A H) k (var 0)) := by
  rw [memberGrid_at]
  exact band_bit (Common.eqb_zero_or_one _ _) (orbitBit_cases _ _ _ _ _ _ _)

theorem memberGrid_iff (E e d D C t A H k : PTm 1) :
    let Z := scaleMat (natCode (weight A d)) (centerColumn d H) d one
    let X := gridPoint Z d (radix H * weight A d) k
    Γ ⊢[PRAAx] Fm.iff (inst2 (memberGrid E e d D C t A H) k (var 0) ≐ one)
      ((orbitBit E e d D C t X ≐ one) ⋏ latticeMem A d X) := by
  rw [memberGrid_at]
  exact Prf.iffI
    (.impI (.andI (right_of_band (orbitBit_cases _ _ _ _ _ _ _) Prf.hyp0)
      (Common.eq_of_eqb (left_of_band (Common.eqb_zero_or_one _ _) Prf.hyp0)).eqSymm))
    (.impI (and_both (eqb_of_eq (Prf.andE₂ Prf.hyp0).eqSymm) (Prf.andE₁ Prf.hyp0)))

#print axioms orbitCosetCount_zero
#print axioms memberGrid_at
#print axioms memberGrid_cases
#print axioms memberGrid_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
