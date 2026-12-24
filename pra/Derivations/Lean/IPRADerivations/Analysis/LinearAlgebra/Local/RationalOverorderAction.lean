import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderTable
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerClosure

/-! # Integral basis actions in the new coordinates

For each basis vector the lattice inclusion gives an integral
matrix and identifies its action after multiplication by C G. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalCosetCode (factor_of_columns)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect integerBasis integer_mul integer_regular)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra (matMul matEq subst_matEq subst_matMul)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A C G X Y T j k : PTm n}

theorem over_action (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ig : Γ ⊢[PRAAx] integerRect G d d) (pg : Γ ⊢[PRAAx] le one (weight G d))
    (hc : Γ ⊢[PRAAx] le one C) (closed : Γ ⊢[PRAAx] overClosed E G d C)
    (hj : Γ ⊢[PRAAx] lt j d) :
    let M := entry (overTable E G d C) j
    Γ ⊢[PRAAx] integerRect M d d ⋏ matEq (matMul (scaleMat (natCode C) G d d) M d d d)
      (multiplied E G d (colOfMat G j d)) d d := by
  have h : Γ ⊢[PRAAx] stabilizes E G d (colOfMat G j d) C := by
    ipra_elim closed at j with [hj] using [overClosed,subst_stabilizes,subst_colOfMat]
  have i := integer_mul (integer_regular ord.andE₂.andE₁ (integer_column ig hj)) ig
  dsimp only
  ipra_rw [overTable_at E G C hj] using [subst_integerRect,subst_matEq,subst_matMul]
  exact factor_of_columns (integer_scale C ig) (scale_positive ig pg hc) i h

theorem over_integral (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ig : Γ ⊢[PRAAx] integerRect G d d) (pg : Γ ⊢[PRAAx] le one (weight G d))
    (hc : Γ ⊢[PRAAx] le one C) (closed : Γ ⊢[PRAAx] overClosed E G d C) :
    Γ ⊢[PRAAx] integerBasis (overTable E G d C) d := by
  unfold integerBasis
  ipra_enter [hj] with [ord,ig,pg,hc,closed] using [subst_orderData,subst_integerRect,
    subst_weight,subst_overClosed,subst_overTable,subst_entry,RationalDeterminantPrimeIntegral.subst_integerMatrix]
  exact (over_action ord ig pg hc closed hj).andE₁

#print axioms over_action
#print axioms over_integral

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
