import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxShift

/-! Compose entrywise congruences and replace an input by any
table at the same precision under an integral left factor. -/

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

private theorem difference (A B C r m : PTm n) :
    Γ ⊢[PRAAx] same (matSub A C r m) (matAdd (matSub A B r m) (matSub B C r m) r m) r m := by
  unfold same row
  ipra_enter [hi,hj] using [subst_matSub,subst_matAdd]
  refine (matSub_at _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ ((matAdd_at _ _ _ _ _ _ hi hj).eqTrans
    (qadd_congr (matSub_at _ _ _ _ _ _ hi hj) (matSub_at _ _ _ _ _ _ hi hj))).eqSymm)
  ipra_gauss_eq

theorem via_table {p k A B C r m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] matDivisible p k (matSub A B r m) r m)
    (hb : Γ ⊢[PRAAx] matDivisible p k (matSub B C r m) r m) :
    Γ ⊢[PRAAx] matDivisible p k (matSub A C r m) r m :=
  matDivisible_of_same (difference A B C _ _) (matDivisible_matAdd hp ha hb)

theorem replace_input {p k C A B Y r m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] matIntegral p C r m) (ha : Γ ⊢[PRAAx] matDivisible p k (matSub A B m m) m m)
    (hb : Γ ⊢[PRAAx] matDivisible p k (matSub (rightMap C B r m m) Y r m) r m) :
    Γ ⊢[PRAAx] matDivisible p k (matSub (rightMap C A r m m) Y r m) r m :=
  via_table hp (matDivisible_of_same (flip (rightMap_sub_right _ _ _ _ _ _))
    (matDivisible_congr_exp (zero_add k) (matDivisible_rightMap hp hc ha))) hb

#print axioms via_table
#print axioms replace_input

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox
