import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartComputed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartLeading
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartFactor

/-! The split-chart test requires two scalar checks at each sample.
The defining polynomial needs precision det(C)·w after scaling,
where w clears the element coefficients. The scaled sampled element
itself needs only integrality. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicNorm (input subst_input)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open Primes (prime)
open RationalArithmetic (multiply_guard subst_multiply guard_congr)
open RationalDeterminantPrimeIntegral (integral subst_integral integralMatrix)
open RationalGaussianEmbedding (embed_multiply negative_congr)
open RationalMatrixProductDeterminant (product product_cell)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalPrimeValuation (nonzero subst_nonzero)
open TerminalIndexedCompanion (unit)
open TerminalIndexedLattice (walk)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "prod" => RationalArithmetic.multiply

def sample (p F H c w T m i : PTm n) :=
  integral p (prod c (sampleValue H T m i)) ⋏
    covered p (prod (cost (vandermonde T m) m) w) (prod c (sampleRoot F T m i))

def allSamples (p F H c w T m : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  sample (Syn.shift p) (Syn.shift F) (Syn.shift H) (Syn.shift c) (Syn.shift w) (Syn.shift T)
    (Syn.shift m) (var 0))

ipra_subst sample [subst_integral,subst_multiply,subst_sampleValue,subst_sampleRoot,
  subst_cost,subst_vandermonde,subst_covered]
ipra_subst allSamples [subst_sample,Syn.subst_shift,Syn.shift_subst]

theorem sample_at {p F H c w T m i : PTm n} (h : Γ ⊢[PRAAx] allSamples p F H c w T m)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] sample p F H c w T m i := by
  ipra_elim h at i with [hi] using [allSamples,subst_sample]

theorem first_sample (F H c T m i : PTm n) (h : Γ ⊢[PRAAx] input F H m zero zero)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (image F H c T m) i zero ≐ prod c (sampleValue H T m i) := by
  have u := guard_congr (product_cell (vandermonde T m) (action F H c m) m i zero hi h.andE₁)
    (RationalFiniteSum.sum_well_formed _ _ _)
  exact canonical_equal_of_embedding _ _ u (multiply_guard _ _) ((first F H c T m i h hi).eqTrans
    ((embed_multiply _ _).eqTrans (qmul_congr (.eqRefl _) (sample_value _ _ _ _ h.andE₂.andE₂ hi))).eqSymm)

theorem sample_test (p F H c w T m i j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] input F H m zero zero) (ht : Γ ⊢[PRAAx] good p T m)
    (hn : Γ ⊢[PRAAx] nonzero (cost (vandermonde T m) m)) (hw : Γ ⊢[PRAAx] nonzero w)
    (hf : Γ ⊢[PRAAx] TerminalLocalCompanion.rows p F m)
    (hh : Γ ⊢[PRAAx] TerminalWeightedCompanion.rows p w H m)
    (a : Γ ⊢[PRAAx] sample p F H c w T m i)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] covered p (cost (vandermonde T m) m)
      (residual (image F H c T m) (vandermonde T m) i j) := by
  have b := weighted_quotient p w F H T m i j hp h ht hf hh hi (le_of_lt hj)
  refine factor _ _ _ _ _ _ _ hp hn hw a.andE₂ b ((residual_at _ _ _ _ _ _ _ h hi hj).eqTrans ?_)
  exact negative_congr ((qmul_congr
    ((embed_multiply _ _).eqTrans (qmul_congr (.eqRefl _) (sample_root _ _ _ _ h.andE₂.andE₁ hi)))
    (quotient_read _ _ _ _ _ _ h hi (le_of_lt hj))).eqTrans (qmul_associative _ _ _)).eqSymm

theorem split_of_values (p F H c w T m i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] input F H m zero zero) (ht : Γ ⊢[PRAAx] good p T m)
    (hn : Γ ⊢[PRAAx] nonzero (cost (vandermonde T m) m)) (hw : Γ ⊢[PRAAx] nonzero w)
    (hf : Γ ⊢[PRAAx] TerminalLocalCompanion.rows p F m)
    (hh : Γ ⊢[PRAAx] TerminalWeightedCompanion.rows p w H m)
    (a : Γ ⊢[PRAAx] allSamples p F H c w T m) :
    Γ ⊢[PRAAx] integralMatrix p (product (vandermonde T m) (walk (action F H c m) (unit m) m i) m) m := by
  refine split_of_tests p F H c T m i hp h ht ?_ hn ?_
  · unfold firstIntegral
    ipra_enter [hi] with [h,a] using [subst_input,subst_allSamples,subst_image]
    exact TerminalLocalCoefficient.transfer _ (first_sample _ _ _ _ _ _ h hi) (sample_at a hi).andE₁
  · unfold tests rowTests
    ipra_enter [hi,hj] with [hp,h,ht,hn,hw,hf,hh,a] using [Fermat.subst_prime,subst_input,subst_good,
      subst_nonzero,subst_cost,subst_vandermonde,subst_image,subst_covered,subst_residual,subst_allSamples,
      TerminalLocalCompanion.subst_rows,TerminalWeightedCompanion.subst_rows]
    exact sample_test _ _ _ _ _ _ _ _ _ hp h ht hn hw hf hh (sample_at a hi) hi hj

#print axioms first_sample
#print axioms sample_test
#print axioms split_of_values

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
