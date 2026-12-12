import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeLossCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalWeightBase
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.PsiModulus
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayScheduleHarmonic
import IPRADerivations.Foundations.PowerTactics

/-! The chosen sixth-power logarithmic reserve pays the full
ninefold harmonic allowance in the original loss estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeLossScale

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S S_one hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper (scaled_dyadic_bounds)
open LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus (le_fact)
open LeanProofs.IPRA.Analysis.Products (fact)
open PrimeRemainderAdmissibleMultiple
  (baseExponent cutoffExponent weightBase weight_base_window)
open PrimeRemainderAdmissibleScale (cutoff_log_dyadic_bounds)
open PrimeRemainderCofinalWeightBase (logDenominator logNumerator)
open PrimeRemainderHarmonicBound (logNum)
open TerminalOriginalPrimeLossCharge (unitCharge)

section General

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cleared_nine (f a L F V G k N : PTm n)
    (hV : Γ ⊢[PRAAx] le V (k*G))
    (hS : Γ ⊢[PRAAx] le (S N (fact N)) ((k+one)*fact N))
    (hL : Γ ⊢[PRAAx] le (num 144*k*(k+one)*F) L) :
    Γ ⊢[PRAAx] le (F*(num 9*(num 4*unitCharge f a L V)*S N (fact N)))
      ((two*fact N)*f*a*(L*L*L)*G) := by
  let H := fact N
  let K := two*f*a*(L*L)
  have estimate := mul_le_mul_left (K*(num 144*F))
    (LeanProofs.IPRA.Common.mul_le_mul hV hS)
  have upper := mul_le_mul_left K (mul_le_mul_right (G*H) hL)
  exact le_trans
    (le_congr (by dsimp only [K,H,unitCharge]; ipra_ring) (by ipra_ring) estimate)
    (le_congr (.eqRefl _) (by dsimp only [K,H]; ipra_ring) upper)

end General

variable {Γ : List (Fm PTm 1)}

private theorem digit_charge (N : PTm 1) (hN : Γ ⊢[PRAAx] le (num 8) N) :
    let k := cutoffExponent N
    Γ ⊢[PRAAx] le (num 288*k*(k+one)+one) (baseExponent N) := by
  intro k
  have h3 : Γ ⊢[PRAAx] le (num 3) (blog N) :=
    le_of_pw_two_lt_succ (lt_of_le_of_lt (le_congr (pw_numeral 2 3).eqSymm (.eqRefl _) hN)
      (lt_blog_all N))
  have hk : Γ ⊢[PRAAx] le (num 4) k := LeanProofs.IPRA.Common.succ_le_succ h3
  have positive : Γ ⊢[PRAAx] le one k := by ipra_le! with [hk]
  have near : Γ ⊢[PRAAx] le (k+one) (two*k) := by ipra_le! with [positive]
  have square := LeanProofs.IPRA.Common.one_le_mul k k positive positive
  have power : Γ ⊢[PRAAx] le (num 256) (pw k (num 4)) :=
    le_congr (pw_numeral 4 4) (.eqRefl _) (pw_le_pw (num 4) hk)
  have reserve : Γ ⊢[PRAAx] le (num 1024*(k*k)) (baseExponent N) :=
    le_congr (by ipra_ring) (by unfold baseExponent; ipra_pow_eq)
      (mul_le_mul_right (k*k) (mul_le_mul_left (num 4) power))
  have charge := add_le_add₂ (mul_le_mul_left (num 288*k) near) square
  ipra_le! with [reserve,charge]

theorem paid_log (M q N : PTm 1)
    (hM : Γ ⊢[PRAAx] le one M) (hq : Γ ⊢[PRAAx] le one q)
    (hN : Γ ⊢[PRAAx] le (num 8) N) (conductor : Γ ⊢[PRAAx] le q N) :
    let k := cutoffExponent N
    Γ ⊢[PRAAx] le (num 144*k*(k+one)*logDenominator M N) (logNumerator M q N) := by
  intro k
  let F := logDenominator M N
  let J := baseExponent N
  let b := weightBase q N
  have budget := mul_le_mul_right F (digit_charge N hN)
  have reserve : Γ ⊢[PRAAx] le (two*(M*pw two J)) F := by
    have step : Γ ⊢[PRAAx] two*(M*pw two J) ≐ M*pw two (succ J) := by ipra_pow_eq
    exact le_congr step.eqSymm (.eqRefl _) (le_trans (le_succ_self _) (le_fact _))
  have interval := weight_base_window q N hq (le_trans (by ipra_le!) hN) conductor
  have low := (cutoff_log_dyadic_bounds M F b J (succ J) hM
    interval.andE₂.andE₁ (le_of_lt interval.andE₂.andE₂)).andE₁
  apply LeanProofs.IPRA.Common.mul_cancel_le LeanProofs.IPRA.Common.one_le_two
  unfold logNumerator
  ipra_le! with [le_trans budget low,reserve]

theorem paid_loss (M q N M' G f a : PTm 1)
    (hM : Γ ⊢[PRAAx] le one M) (hq : Γ ⊢[PRAAx] le one q)
    (hN : Γ ⊢[PRAAx] le (num 8) N) (conductor : Γ ⊢[PRAAx] le q N) :
    let L := logNumerator M q N
    let F := logDenominator M N
    let V := logNum M' G N
    Γ ⊢[PRAAx] le (F*(num 9*(num 4*unitCharge f a L V)*S N (fact N)))
      ((two*fact N)*f*a*(L*L*L)*G) := by
  intro L F V
  let k := cutoffExponent N
  let H := fact N
  have cut : Γ ⊢[PRAAx] le N (pw two k) := le_of_lt (lt_blog_all N)
  have logV := DecayScheduleHarmonic.log_num_le_cutoff M' G N k cut
  have atPow := (scaled_dyadic_bounds (Γ := Γ) one H k).andE₁
  have fromN := le_trans (S_mono H cut)
    (le_congr (congrAp2 (sumF hB) (one_mul _) (.eqRefl _)) (.eqRefl _) atPow)
  have oneH := S_one (Γ := Γ) H
  have hS : Γ ⊢[PRAAx] le (S N H) ((k+one)*H) :=
    le_congr (.eqRefl _) ((congrAdd ((congrAp2 (sumF hB) (pw_zero two).eqSymm (.eqRefl _)).eqTrans oneH)
      (.eqRefl _)).eqTrans (by ipra_ring)) fromN
  exact cleared_nine f a L F V G k N logV hS (paid_log M q N hM hq hN conductor)

#print axioms paid_loss

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeLossScale
