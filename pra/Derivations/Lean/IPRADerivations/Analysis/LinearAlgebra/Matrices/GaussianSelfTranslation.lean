import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSelfComparison
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFilteredTranslation

/-! # Translation of the zero compression error

With the compression itself as comparison model, every residual
vanishes for every multiplier, including singular multipliers.
Neither the support nor any group law enters the estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (subst_factorRank)
open RationalMatrixAlgebra (identityMat subst_identityMat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem translation_self (tag U : PTm 2) (V G W m s u N i w z D : PTm n) :
    Γ ⊢[PRAAx] translationEntries (errors U (compressions U)) tag V s N i
      (selfData G W m s u) w z D := by
  unfold translationEntries
  ipra_enter [_ht,_hit] using [subst_radius,subst_inst2,subst_residual,subst_selfData]
  exact radius_zeroCells _ (Common.one_le_succ _)
    (residual_zeroCells _ (compression_zero _ _ _ _ _ _ _) (compression_zero _ _ _ _ _ _ _))

theorem retained_self (side : Bool) (U K : PTm 2) (W m s q p d f b u x y : PTm n) :
    Γ ⊢[PRAAx] retainedTranslations side U (compressions U) K W m s q p d f b u
      (orbitData (identityMat m) W m s u) x y := by
  unfold retainedTranslations
  ipra_enter [_hi,_hx,_hy] using [Simultaneous.subst_total,Simultaneous.subst_args,subst_factorRank,
    subst_inst2,subst_translationEntries,subst_identityMat,subst_errorData,subst_orbitData]
  exact translation_self _ _ _ _ _ _ _ _ _ _ _ _ _

#print axioms translation_self
#print axioms retained_self

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
