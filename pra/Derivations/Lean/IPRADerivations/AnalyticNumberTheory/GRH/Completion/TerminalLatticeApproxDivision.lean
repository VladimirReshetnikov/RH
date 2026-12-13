import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxMoments

/-! Divide a rational divisible by p^k, including zero, by the
coded power. Apply the same operation separately to real and imaginary parts. -/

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
open RationalNormalForm (wellFormed normalize_well_formed)
open RationalArithmetic (multiply multiply_guard add add_guard negative)
open RationalGaussianEmbedding (scalarZero embed_zero embed_add embed_negative embed_canonical)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalPrimeValuation (value nonzero value_ratio)
open TerminalLatticeChart (divide divide_integral covered cancel)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_zero_exp qDivisible)
open GaussianRationalHorner (canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitScale (p k : PTm n) := ratio p k zero
def quotient (d x : PTm n) := pairT (divide (fstT x) d) (divide (sndT x) d)
ipra_subst unitScale
ipra_subst quotient [TerminalLatticeChart.subst_divide]

private theorem payment (p k x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] sDivisible p k x) :
    Γ ⊢[PRAAx] covered p (unitScale p k) x := by
  have a := RationalDeterminantPrimeIntegral.denominator_valuation_zero p x hp h.andE₁
  have b : Γ ⊢[PRAAx] ZT.eq (value p (unitScale p k)) (ZT.ofNat k) := (value_ratio p k zero hp).andE₂
  unfold covered
  ipra_enter [nz] with [hp,h,a,b]
  have l := ValuationAdd.le_val_of_dvd hp.andE₁ (Common.pos_of_one_le nz) h.andE₂
  refine PolynomialBisection.zle_congr (ZT.toZ_eq b).symm rfl ?_
  change _ ⊢[PRAAx] le (k+(value p x).neg) ((value p x).pos+zero)
  ipra_rw [a,add_zero k,add_zero (value p x).pos]
  exact l

theorem quotient_integral (p k x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] qDivisible p k x) (hx : Γ ⊢[PRAAx] canonical x) :
    Γ ⊢[PRAAx] qIntegral p (quotient (unitScale p k) x) := by
  have a := (value_ratio p k zero hp).andE₁
  have c := divide_integral _ _ _ hp a hx.andE₂.andE₁ (payment _ _ _ hp h.andE₁)
  have d := divide_integral _ _ _ hp a hx.andE₂.andE₂ (payment _ _ _ hp h.andE₂)
  exact .andI (sDivisible_zero_exp (TerminalLocalCoefficient.transfer _ (fst_pair _ _) c))
    (sDivisible_zero_exp (TerminalLocalCoefficient.transfer _ (snd_pair _ _) d))

#print axioms quotient_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox
