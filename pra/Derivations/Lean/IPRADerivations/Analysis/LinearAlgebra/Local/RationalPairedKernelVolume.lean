import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedKernelClass
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPairSymmetry

/-! # The volume of two successive kernel restrictions

The paired test identifies the resulting lattice with mA on integral
columns. Its absolute determinant therefore gains a factor of m^d. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn subst_latticeMem mutual_columns_weight)
open RationalDeterminantTransfer (absolute_weight scaled_weight)
open RationalDivision (rationalEq_symm rationalEq_trans)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (weight)
open RationalLatticeBox (integer_column)
open RationalMatrixScaling (subst_scaleMat)
open RationalOrthogonalBasis (natCode_inj)
open RationalSignedInteger (subst_natCode)
open RationalStarAlgebraTraceForm (subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T S R m H I J L : PTm n}

theorem paired_volume (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L) :
    Γ ⊢[PRAAx] weight (idealKernel E (idealKernel E A d S m) d T m) d ≐ weight A d * pw m d := by
  have hm := pair.andE₂.andE₂.andE₂.andE₁
  have k := kernel_full ord (kernel_full ord a pair.andE₂.andE₁ hm) pair.andE₁ hm
  have p := dilation_full ord a hm
  have vol := natCode_inj (rationalEq_trans (rationalEq_symm (absolute_weight (integer_scale m a.andE₁)))
    (scaled_weight m a.andE₁))
  refine (mutual_columns_weight k.andE₁ k.andE₂.andE₁ p.andE₁ p.andE₂.andE₁ ?_ ?_).eqTrans
    (vol.eqTrans (mul_comm _ _))
  all_goals
    unfold columnsIn
    ipra_enter [hj] with [ord,a,pair,k,p] using [subst_orderData,subst_fullIdeal,
      subst_kernelPair,subst_scaleMat,subst_natCode,subst_idealKernel,subst_latticeMem,subst_colOfMat]
    unfold kernelPair at pair
    ipra_rcases pair as ⟨it,is',ir,hm,eq,bez⟩
  · exact (paired_test ord a it is' ir hm eq bez (integer_column p.andE₁ hj)).iffMpr
      (ideal_column ord p hj)
  · exact (paired_test ord a it is' ir hm eq bez (integer_column k.andE₁ hj)).iffMp
      (ideal_column ord k hj)

#print axioms paired_volume

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
