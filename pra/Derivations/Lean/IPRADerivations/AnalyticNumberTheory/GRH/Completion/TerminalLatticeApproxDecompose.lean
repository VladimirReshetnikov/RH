import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxResidual

/-! Write a rectangular congruence as an exact equality with a
computed integral error coefficient. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def errorTable (p k A B r m : PTm n) := normalized p k (matSub A B r m) r m
ipra_subst errorTable

theorem error_integral (p k A B r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matDivisible p k (matSub A B r m) r m) :
    Γ ⊢[PRAAx] matIntegral p (errorTable p k A B r m) r m :=
  normalized_integral _ _ _ _ _ hp (matSub_canonical _ _ _ _) h

private theorem subtract (A B r m : PTm n) (ha : Γ ⊢[PRAAx] canonicalCells A r m) :
    Γ ⊢[PRAAx] same A (matAdd B (matSub A B r m) r m) r m := by
  unfold same row
  ipra_enter [hi,hj] with [ha] using [subst_canonicalCells,subst_matAdd,subst_matSub]
  have hc := canonical_at ha hi hj
  apply Prf.eqSymm
  refine (matAdd_at _ _ _ _ _ _ hi hj).eqTrans ?_
  refine (qadd_congr (.eqRefl _) (matSub_at _ _ _ _ _ _ hi hj)).eqTrans ?_
  ipra_gauss_eq with [hc]

theorem decompose (p k A B r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] canonicalCells A r m) :
    Γ ⊢[PRAAx] same A (matAdd B (matScale (factor p k) (errorTable p k A B r m) r m) r m) r m :=
  chain (subtract _ _ _ _ ha) (matAdd_congr (same_refl _ _ _)
    (flip (restores _ _ _ _ _ hp (matSub_canonical _ _ _ _))))

theorem lift_canonical (G m : PTm n) : Γ ⊢[PRAAx] canonicalCells (lift G m) m m := by
  unfold canonicalCells canonicalRow
  ipra_enter [hi,hj] using [subst_lift]
  exact canonical_congr (matrix_lookup _ _ _ _ _ hi hj) (RationalGaussianEmbedding.embed_canonical _)

#print axioms error_integral
#print axioms decompose
#print axioms lift_canonical

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox
