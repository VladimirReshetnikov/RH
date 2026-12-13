import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxClear

/-! Cancel the common power after factoring it out of a divisible
matrix. Canonicality is required only of the original matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow subst_integralMatrix)
open RationalGaussianEmbedding (embed embed_congr embed_multiply subst_embed)
open RationalMatrixProductDeterminant (product subst_product)
open RationalPrimeValuation (ratio subst_ratio)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open SpreadCodedMatrixAlgebra (matScale matScale_at matAdd matAdd_congr matScale_congr
  subst_matScale subst_matAdd)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible_of_same matIntegral_rightMap
  matDivisible_at subst_matIntegral qIntegral qDivisible_congr)
open SpreadMatrixTrace (same flip chain pre post assoc subst_same)
open TerminalIndexedMatrix (lift subst_lift lift_product)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (canonical_congr canonical_pair)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open SpreadCodedMatrixAlgebra (canonicalCells canonicalRow canonical_at subst_canonicalCells
  matSub matSub_at subst_matSub matSub_canonical matAdd_at same_refl rightMap_canonical)
open SpreadMatrixTrace (row subst_row)
open SpreadCodedPAdicIntegrality (matDivisible matDivisibleRow subst_matDivisible)
open SpreadCodedMatrixAlgebra (matScale_sub matSub_congr matScale_mul matScale_one
  matScale_canonical rightMap_scale_right rightMap_sub_right)
open SpreadCodedPAdicIntegrality (qDivisible sDivisible sDivisible_congr sDivisible_normalize
  matDivisible_congr_exp matDivisible_matScale matDivisible_matAdd matDivisible_rightMap)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cancel_scaled (p d k A r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] canonicalCells A r m)
    (h : Γ ⊢[PRAAx] matDivisible p (d+k) (matScale (factor p d) A r m) r m) :
    Γ ⊢[PRAAx] matDivisible p k A r m := by
  let Y := matScale (factor p d) A r m
  let E := normalized p (d+k) Y r m
  have hy : Γ ⊢[PRAAx] canonicalCells Y r m := matScale_canonical _ _ _ _
  have e : Γ ⊢[PRAAx] qmul (factor p d) (factor p k) ≐ factor p (d+k) := by
    refine (embed_multiply _ _).eqSymm.eqTrans (embed_congr ((TerminalIndexedRatio.add _ _ _ _ _ hp).eqTrans ?_))
    ipra_rw [zero_add zero]
  have a := chain (matScale_mul (factor p d) (factor p k) E r m)
    (matScale_congr e (same_refl _ _ _))
  have b := chain a (restores _ _ _ _ _ hp hy)
  have c := matScale_congr (Prf.eqRefl (embed (ratio p zero d))) (flip b)
  have f := chain (flip (unscale p d A r m hp ha))
    (chain c (unscale _ _ _ _ _ hp (matScale_canonical _ _ _ _)))
  exact matDivisible_of_same f (divisible_scale _ _ _ _ _ hp
    (normalized_integral _ _ _ _ _ hp hy h))

#print axioms cancel_scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox
