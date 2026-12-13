import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxDivision

/-! Cancellation of the two component quotients is literal on
canonical Gaussian entries, including zero entries. -/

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
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left)
open RationalArithmetic (subst_negative subst_add subst_multiply)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem add_zero_part (x y : PTm n) (hx : Γ ⊢[PRAAx] wellFormed x)
    (h : Γ ⊢[PRAAx] embed y ≐ qzero) :
    Γ ⊢[PRAAx] add x y ≐ x :=
  canonical_equal_of_embedding _ _ (add_guard _ _) hx ((embed_add _ _).eqTrans
    ((qadd_congr (.eqRefl _) h).eqTrans (GaussianReciprocalHorner.qadd_zero_right _ (embed_canonical _))))

private theorem zero_product (y : PTm n) :
    Γ ⊢[PRAAx] embed (multiply scalarZero y) ≐ qzero :=
  (embed_multiply _ _).eqTrans ((qmul_congr embed_zero (.eqRefl _)).eqTrans (qmul_zero_left _))

private theorem zero_negative (y : PTm n) :
    Γ ⊢[PRAAx] embed (negative (multiply scalarZero y)) ≐ qzero := by
  refine (embed_negative _).eqTrans ?_
  ipra_rw [zero_product y] using [GaussianRationalMetric.subst_qnegative]
  ipra_gauss_eq

private theorem scalar_pair (d x y : PTm n) (hd : Γ ⊢[PRAAx] wellFormed d) :
    Γ ⊢[PRAAx] qmul (embed d) (pairT x y) ≐ pairT (multiply d x) (multiply d y) := by
  have a : Γ ⊢[PRAAx] fstT (embed d) ≐ d := (fst_pair _ _).eqTrans
    (canonical_equal_of_embedding _ _ (RationalArithmetic.recode_guard _) hd
      (RationalGaussianEmbedding.embed_recode d))
  have b : Γ ⊢[PRAAx] sndT (embed d) ≐ scalarZero := snd_pair _ _
  unfold qmul
  ipra_rw [a,b,fst_pair x y,snd_pair x y] using [subst_add,subst_multiply,subst_negative]
  exact congrPairT (add_zero_part _ _ (multiply_guard _ _) (zero_negative y))
    (add_zero_part _ _ (multiply_guard _ _) (zero_product x))

theorem quotient_eq (p k x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] canonical x) :
    Γ ⊢[PRAAx] qmul (factor p k) (quotient (unitScale p k) x) ≐ x := by
  have a := (value_ratio p k zero hp).andE₁
  have d : Γ ⊢[PRAAx] wellFormed (unitScale p k) :=
    normalize_well_formed _ _ (pw_one_le (le_trans (le_succ_self one) hp.andE₁) _)
  refine (scalar_pair _ _ _ d).eqTrans ?_
  exact (congrPairT (cancel _ _ a h.andE₂.andE₁) (cancel _ _ a h.andE₂.andE₂)).eqTrans h.andE₁.eqSymm

#print axioms quotient_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox
