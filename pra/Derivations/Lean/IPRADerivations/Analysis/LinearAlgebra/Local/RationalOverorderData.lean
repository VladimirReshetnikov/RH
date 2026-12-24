import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderAlgebra
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderField
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderUnit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisBound

/-! # An integral order from the stabilizer of a full ideal

The degree is unchanged. The multiplication table and unit are
computed in the basis G/C, with a new entry bound from the table. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockTriangular (subst_zeroMat)
open RationalCosetCode (latticeMem)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra (matEq matMul subst_matEq)
open RationalMatrixScaling (scaleMat)
open RationalPrimeValuation (subst_nonzero)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (subst_regRep subst_algNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A C G X Y T U B m j k : PTm n}

theorem over_data (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ig : Γ ⊢[PRAAx] integerRect G d d) (pg : Γ ⊢[PRAAx] le one (weight G d))
    (hc : Γ ⊢[PRAAx] le one C) (closed : Γ ⊢[PRAAx] overClosed E G d C)
    (iu : Γ ⊢[PRAAx] integerRect U d one)
    (unit : Γ ⊢[PRAAx] matEq (matMul G U d d one) (scaleMat (natCode C) e d one) d one) :
    Γ ⊢[PRAAx] orderData (overTable E G d C) U d (basisBound (overTable E G d C) d) := by
  refine ipra_and [.andI (over_algebra ord ig pg hc closed unit) ?_,
    over_integral ord ig pg hc closed,iu,basis_bound _ _,ord.andE₂.andE₂.andE₂.andE₂]
  ipra_enter [] with [ord,ig,pg,hc,closed] using [subst_orderData,subst_integerRect,
    subst_weight,subst_overClosed,subst_overTable,subst_matEq,subst_zeroMat,subst_regRep,
    subst_nonzero,subst_algNorm]
  exact over_field_at ord ig pg hc (over_change (var 0) ord ig pg hc closed)

theorem stabilizer_order (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hc : Γ ⊢[PRAAx] le one C)
    (unit : Γ ⊢[PRAAx] latticeMem A d (scaleMat (natCode C) e d one)) :
    let G := stage E A d C d
    Γ ⊢[PRAAx] orderData (overTable E G d C) (overUnit G e d C) d (basisBound (overTable E G d C) d) := by
  have f := stage_full ord a hc (le_refl d)
  have u := over_unit ord a hc
  exact over_data ord f.andE₁ f.andE₂ hc (stabilizer_closure ord a hc unit) u.andE₁ u.andE₂

#print axioms over_data
#print axioms stabilizer_order

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
