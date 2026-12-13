import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartTrace

/-! The first m outputs of the Hankel cofactor are zero except at
the final index, where the output is the determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalSupMetric (numeratorOf)
open TerminalNewtonPrefix (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRowSpan (columnData subst_columnData)
open RationalGaussianEmbedding (embed embed_congr embed_zero embed_one scalarZero scalarOne)
open RationalFiniteSum (sum subst_sum sum_well_formed)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalRowSpanGaussianEmbedding (columnBody column_body_at)
open TerminalTraceRecovery (trace subst_trace hankel subst_hankel nonsingular subst_nonsingular modulus subst_modulus)
open TerminalLatticeDescent (hankel_rank hankel_integral loss subst_loss)
open RationalDeterminantPrimeIntegral (integral integral_sum integralTerms integral_multiply)
local notation "vp" => RationalPrimeValuation.value
local notation "prod" => RationalArithmetic.multiply
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open TerminalTraceRecovery (hankelBody)
open RationalPrimeValuation (congr_value)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_congr zabs_ofNat)
open RationalNormalForm (absolute_scale_right)

theorem first_moments (p T m j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (he : Γ ⊢[PRAAx] lt (pred m) m) (hj : Γ ⊢[PRAAx] lt j m) (h : Γ ⊢[PRAAx] nonsingular T m) :
    Γ ⊢[PRAAx] embed (moment T m j) ≐ qmul (delta (pred m) j) (embed (cost (hankel T m) m)) := by
  have v := get (left_eq p _ _ hp (hankel_rank _ _ h)) he hj
  refine (embed_congr (moment_column T m j (hankel T m) m j he hj ?_)).eqTrans
    ((embedded _ _ _ _ _ _ _ he hj).eqTrans (v.eqTrans (TerminalIndexedScale.entry _ _ _ _ he hj)))
  unfold agrees
  ipra_enter [hi] with [hj] using [subst_trace,subst_hankel,subst_cell]
  ipra_scope i sh Δ shifting [T,m,j]
  refine (table_lookup hankelBody m' m' T' i j' hi hj).eqTrans ?_
  ipra_eval [hankelBody]

theorem at_pivot (p T m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (he : Γ ⊢[PRAAx] lt (pred m) m) (h : Γ ⊢[PRAAx] nonsingular T m) :
    Γ ⊢[PRAAx] inst2 response (pred m) (pairT T m) ≐ cost (hankel T m) m := by
  refine (response_at _ _ _).eqTrans (canonical_equal_of_embedding _ _ (sum_well_formed _ _ _)
    (RationalScalarDeterminantGaussianEmbedding.determinant_well_formed _ _) ?_)
  exact (first_moments p _ _ _ hp he he h).eqTrans ((qmul_congr (delta_equal _ _ (.eqRefl _)) (.eqRefl _)).eqTrans
    (GaussianPolynomialDeterminantTerms.one_mul_canonical _ (RationalGaussianEmbedding.embed_canonical _)))

private theorem zero_abs : Γ ⊢[PRAAx] zabs (numeratorOf (scalarZero : PTm n)) ≐ zero := by
  have e := zabs_congr (ZT.toZ_eq (RationalGaussianEmbedding.scalar_zero_represents (Γ := Γ) one))
  exact (Common.mul_one_right _).eqSymm.eqTrans ((absolute_scale_right _ _).eqSymm.eqTrans
    (e.eqSymm.eqTrans ((absolute_scale_right _ _).eqTrans (mul_eq_zero_of_left (zabs_ofNat zero)))))

theorem after_pivot (p T m j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (he : Γ ⊢[PRAAx] lt (pred m) m) (h : Γ ⊢[PRAAx] nonsingular T m)
    (hj : Γ ⊢[PRAAx] nonzero (inst2 response j (pairT T m))) :
    Γ ⊢[PRAAx] le (pred m) j := by
  ipra_cases (lt_or_le j (pred m)) as [lo,ok] with [hp,he,h,hj]
  · have u := first_moments p T m j hp he (lt_of_lt_of_le lo (le_of_lt he)) h
    have neq : lt j (pred m) :: Γ ⊢[PRAAx] neg (pred m ≐ j) :=
      .impI ((Common.ne_of_lt lo).wk.impE Prf.hyp0.eqSymm)
    have z := (embed_congr (response_at T m j)).eqTrans (u.eqTrans
      ((qmul_congr (delta_unequal _ _ neq) (.eqRefl _)).eqTrans (qmul_zero_left _)))
    have t := (RationalGaussianEmbedding.embed_eq_iff _ _).iffMp (embed_zero.eqTrans z.eqSymm)
    exact lt_zero_absurd _ (le_congr (.eqRefl _) zero_abs (congr_value _ _ _ hp hj t).andE₁)
  · exact ok

#print axioms first_moments
#print axioms at_pivot
#print axioms after_pivot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
