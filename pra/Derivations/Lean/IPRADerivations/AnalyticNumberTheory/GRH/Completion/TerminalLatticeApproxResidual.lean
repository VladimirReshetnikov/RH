import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxCancel

/-! Realize a matrix congruence error by an integral table of
quotients, with a literal identity on multiplying back. -/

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

private def residualBody : PTm 3 :=
  quotient (fstT (var 2)) (cell (sndT (var 2)) (var 0) (var 1))

def normalized (p k D r m : PTm n) := table residualBody r m (pairT (unitScale p k) D)
ipra_subst normalized

theorem normalized_at (p k D r m i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (normalized p k D r m) i j ≐ quotient (unitScale p k) (cell D i j) := by
  refine (table_lookup residualBody r m (pairT (unitScale p k) D) i j hi hj).eqTrans ?_
  ipra_eval [residualBody,subst_quotient]

theorem normalized_canonical (p k D r m : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (normalized p k D r m) r m := by
  unfold canonicalCells canonicalRow
  ipra_enter [hi,hj] using [subst_normalized]
  refine canonical_congr (normalized_at _ _ _ _ _ _ _ hi hj) ?_
  exact canonical_pair _ _ (RationalArithmetic.multiply_guard _ _) (RationalArithmetic.multiply_guard _ _)

theorem normalized_integral (p k D r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] canonicalCells D r m) (h : Γ ⊢[PRAAx] matDivisible p k D r m) :
    Γ ⊢[PRAAx] matIntegral p (normalized p k D r m) r m := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi,hj] with [hp,h,hd] using [Fermat.subst_prime,subst_normalized,subst_matDivisible,
    subst_canonicalCells]
  exact qDivisible_congr _ _ (normalized_at _ _ _ _ _ _ _ hi hj).eqSymm
    (quotient_integral _ _ _ hp (matDivisible_at h hi hj) (canonical_at hd hi hj))

theorem restores (p k D r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] canonicalCells D r m) :
    Γ ⊢[PRAAx] same (matScale (factor p k) (normalized p k D r m) r m) D r m := by
  unfold same row
  ipra_enter [hi,hj] with [hp,hd] using [Fermat.subst_prime,subst_normalized,subst_factor,
    subst_matScale,subst_canonicalCells]
  refine (matScale_at _ _ _ _ _ _ hi hj).eqTrans ?_
  exact (qmul_congr (.eqRefl _) (normalized_at _ _ _ _ _ _ _ hi hj)).eqTrans
    (quotient_eq _ _ _ hp (canonical_at hd hi hj))

#print axioms normalized_at
#print axioms normalized_canonical
#print axioms normalized_integral
#print axioms restores

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox
