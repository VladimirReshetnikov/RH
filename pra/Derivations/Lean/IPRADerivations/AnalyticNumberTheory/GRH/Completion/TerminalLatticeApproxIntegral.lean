import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotTrace

/-! Transfer integral entries between rational power products and
the coded Gaussian matrices used for local approximations. -/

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
open RationalArithmetic (recode_guard guard_congr recode_equal)
open RationalNormalForm (wellFormed normalize_well_formed)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open SpreadCodedPAdicIntegrality (matDivisible matDivisibleRow sDivisible_zero_exp)
open TerminalIndexedDenominator (digits subst_digits clear enough)
open TerminalLocalCoefficient (transfer integer)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem canonical (x : PTm n) (h : Γ ⊢[PRAAx] wellFormed x) :
    Γ ⊢[PRAAx] fstT (embed x) ≐ x := by
  refine (fst_pair _ _).eqTrans (canonical_equal_of_embedding _ _ (recode_guard _) h ?_)
  exact RationalGaussianEmbedding.embed_equal _ _ (recode_equal x)

theorem embedded (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] wellFormed x) (a : Γ ⊢[PRAAx] integral p x) :
    Γ ⊢[PRAAx] qIntegral p (embed x) :=
  .andI (sDivisible_zero_exp (transfer _ (canonical x h) a))
    (sDivisible_zero_exp (transfer _ (snd_pair _ _) (integer _ _ hp)))

theorem product_int (p A B m : PTm n)
    (h : Γ ⊢[PRAAx] matIntegral p (lift (product A B m) m) m m) :
    Γ ⊢[PRAAx] integralMatrix p (product A B m) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [h] using [subst_matIntegral,subst_lift]
  ipra_scope [i,j] sh Δ shifting [A,B,m,p]
  have a := qDivisible_congr p' zero (matrix_lookup _ _ _ _ _ hi hj) (matDivisible_at h hi hj)
  have hw := guard_congr (RationalMatrixProductDeterminant.product_cell A' B' m' i j hi hj)
    (RationalFiniteSum.sum_well_formed _ _ _)
  exact transfer _ (canonical _ hw).eqSymm a.andE₁.andE₁

def factor (p k : PTm n) := embed (ratio p k zero)
def weighed (p k Y m : PTm n) := matScale (factor p k) (lift Y m) m m
ipra_subst factor
ipra_subst weighed

theorem factor_integral (p k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qIntegral p (factor p k) := by
  refine embedded _ _ hp (normalize_well_formed _ _ (pw_one_le (le_trans (le_succ_self one) hp.andE₁) _)) ?_
  unfold ratio
  ipra_rw [pw_zero p] using [RationalIntegerNormalization.subst_normalize,
    RationalDeterminantPrimeIntegral.subst_integral]
  exact integer _ _ hp

theorem initial (p Y m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] matIntegral p (weighed p (digits p Y m) Y m) m m := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi,hj] with [hp] using [Fermat.subst_prime,subst_weighed,subst_digits]
  ipra_scope [i,j] sh Δ shifting [p,Y,m]
  let d := ratio p' (digits p' Y' m') zero
  have a := clear p' (cell Y' i j) _ hp (enough p' Y' m' i j hi hj)
  have e := (matScale_at (embed d) (lift Y' m') m' m' i j hi hj).eqTrans
    ((GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (matrix_lookup _ _ _ _ _ hi hj)).eqTrans
      (embed_multiply _ _).eqSymm)
  exact qDivisible_congr _ _ e.eqSymm (embedded _ _ hp (RationalArithmetic.multiply_guard _ _) a)

#print axioms embedded
#print axioms product_int
#print axioms factor_integral
#print axioms initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox
