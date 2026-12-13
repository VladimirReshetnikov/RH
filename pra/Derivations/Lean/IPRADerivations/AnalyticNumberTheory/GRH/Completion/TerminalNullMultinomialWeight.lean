import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialValuation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainPower

/-! The coefficient of a prime-power expansion at a coded exponent
vector, over exact rationals. A pure exponent selects a single
power even before passing to residue classes. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry entry_congr)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open TerminalFillingKronecker (totalDegree)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply integral_normalize)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalScalarDeterminantGaussianEmbedding (product product_zero product_succ subst_product)
open RationalScalarPowerGaussianEmbedding (power power_zero power_succ power_canonical subst_power)
open RationalSumConstants (multiply_one_right)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_QF subst_sDivisible sDivisible_congr
  sDivisible_normalize sDivisible_zero_exp sDivisible_multiply sDivisible_congr_exp)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def factors : PTm 2 :=
  power (entry (fstT (var 1)) (var 0)) (entry (sndT (var 1)) (var 0))

def powers (Z A N : PTm n) := product factors N (pairT Z A)
ipra_subst powers

def weighted (Z A N : PTm n) :=
  multiply (normalize (ZT.ofNat (multinomial A N)) one) (powers Z A N)
ipra_subst weighted

theorem powers_zero (Z A : PTm n) :
    Γ ⊢[PRAAx] powers Z A zero ≐ scalarOne := product_zero _ _

theorem powers_step (Z A i : PTm n) :
    Γ ⊢[PRAAx] powers Z A (succ i) ≐ multiply (powers Z A i) (power (entry Z i) (entry A i)) := by
  refine (product_succ factors _ _).eqTrans (multiply_congr (.eqRefl _) ?_)
  simp only [factors,inst2,subst_power,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair Z A,snd_pair Z A] using [subst_power,subst_entry]

private theorem pure_factor (Z A N t i j : PTm n) (h : Γ ⊢[PRAAx] pureAt A N t i)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] power (entry Z j) (entry A j) ≐ power (entry Z i) (entry A j) := by
  ipra_cases (eq_or_ne j i) as [eq,ne] with [h,hj]
  · exact congrAp2 _ (.eqRefl _) (entry_congr (.eqRefl _) eq)
  · ipra_rw [pure_other _ _ _ _ _ h hj ne,power_zero,power_zero] using [subst_power]

theorem powers_pure (Z A N t i : PTm n) (h : Γ ⊢[PRAAx] pureAt A N t i) :
    Γ ⊢[PRAAx] powers Z A N ≐ power (entry Z i) (totalDegree A N) := by
  ipra_induct_upto N using [subst_powers,subst_power,subst_entry,totalDegree]
  · ipra_rw [powers_zero,degree_zero,power_zero] using [subst_power]
  · ipra_step [ih,hj] with [h] using [subst_powers,subst_power,subst_entry,totalDegree,subst_pureAt]
    refine (powers_step _ _ _).eqTrans ((multiply_congr ih (pure_factor _ _ _ _ _ _ h hj)).eqTrans ?_)
    exact ((congrAp2 _ (degree_succ _ _) (.eqRefl _)).eqTrans (TerminalJetChain.joined _ _ _)).eqSymm

theorem weighted_pure (Z A N t i : PTm n) (degree : Γ ⊢[PRAAx] totalDegree A N ≐ t)
    (h : Γ ⊢[PRAAx] pureAt A N t i) (oneCoeff : Γ ⊢[PRAAx] multinomial A N ≐ one) :
    Γ ⊢[PRAAx] weighted Z A N ≐ power (entry Z i) t := by
  unfold weighted
  ipra_rw [oneCoeff,powers_pure Z A N t i h,degree] using
    [subst_normalize,ZT.subst_ofNat,subst_power,subst_multiply]
  exact (multiply_commutative _ _).eqTrans (multiply_one_right _ (power_canonical _ _))

#print axioms powers_step
#print axioms powers_pure
#print axioms weighted_pure

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
