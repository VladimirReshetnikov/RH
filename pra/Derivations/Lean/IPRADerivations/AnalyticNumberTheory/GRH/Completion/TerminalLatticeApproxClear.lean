import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxProgram

/-! Multiplication by p^d shifts the divisibility test by exactly d.
The reverse implication will allow an integral action table to be
used even when the charged matrix itself has denominators. -/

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
open private canonical from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factor_divisible (p k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qDivisible p k (factor p k) := by
  have h := Valuation.pw_pos' (Common.pos_of_two_le hp.andE₁) k
  have d : Γ ⊢[PRAAx] dvd (pw p k) (pw p k) :=
    dvd_of_eq' h (w := one) (Common.mul_one_right _).eqSymm
  have a : Γ ⊢[PRAAx] sDivisible p k (ratio p k zero) := by
    unfold ratio
    ipra_rw [pw_zero p] using [RationalIntegerNormalization.subst_normalize,
      SpreadCodedPAdicIntegrality.subst_sDivisible]
    exact sDivisible_normalize hp (le_refl one) (ValuationMul.not_dvd_one hp.andE₁)
      (dvd_congr (zabs_ofNat _).eqSymm d)
  have b : Γ ⊢[PRAAx] sDivisible p k RationalGaussianEmbedding.scalarZero :=
    sDivisible_normalize hp (le_refl one) (ValuationMul.not_dvd_one hp.andE₁)
      (dvd_congr (zabs_ofNat _).eqSymm (dvd_of_eq' h (w := zero) (mul_zero _).eqSymm))
  have w := RationalNormalForm.normalize_well_formed (ZT.ofNat (pw p k)) _
    (pw_one_le (le_trans (le_succ_self one) hp.andE₁) zero)
  exact .andI (sDivisible_congr _ _ (canonical (ratio p k zero) w).eqSymm a)
    (sDivisible_congr _ _ (snd_pair _ _).eqSymm b)

theorem unscale (p d A r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] canonicalCells A r m) :
    Γ ⊢[PRAAx] same (matScale (embed (ratio p zero d)) (matScale (factor p d) A r m) r m) A r m := by
  have e := (embed_multiply _ _).eqSymm.eqTrans
    ((embed_congr (TerminalIndexSplit.reciprocal p zero d hp)).eqTrans RationalGaussianEmbedding.embed_one)
  exact chain (matScale_mul _ _ _ _ _)
    (chain (matScale_congr e (same_refl _ _ _)) (matScale_one _ _ _ ha))

theorem divisible_scale (p k A r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] matIntegral p A r m) :
    Γ ⊢[PRAAx] matDivisible p k (matScale (factor p k) A r m) r m :=
  matDivisible_congr_exp (add_zero k) (matDivisible_matScale hp (factor_divisible p k hp) ha)

#print axioms factor_divisible
#print axioms unscale
#print axioms divisible_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox
