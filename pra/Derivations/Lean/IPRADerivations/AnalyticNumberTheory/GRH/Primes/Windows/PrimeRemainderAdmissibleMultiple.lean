import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleScale
import IPRADerivations.Core.OrderTactics

/-! Choose an exact multiple of the far cutoff and the original
conductor factor with room for its sixth logarithmic power. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderAdmissibleMultiple

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog blog_le_of_le_pw lt_blog_all)
open PrimeRemainderAdmissibleScale (cutoff_log_dyadic_bounds leastCutoffMultiple least_cutoff_multiple_dyadic)
open PrimeRemainderHarmonicBound (logNum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cutoffExponent (N : PTm n) : PTm n := succ (blog N)

def baseExponent (N : PTm n) : PTm n := num 4*pw (cutoffExponent N) (num 6)

/-- The exact integer weight base at the given ordinary far cutoff. -/
def weightBase (q N : PTm n) : PTm n := leastCutoffMultiple (pw two (baseExponent N)) (q*N)

theorem weight_base_window (q N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le one N)
    (conductor : Γ ⊢[PRAAx] le q N) :
    let b := weightBase q N
    Γ ⊢[PRAAx] dvd (q*N) b ⋏ le (pw two (baseExponent N)) b ⋏ lt b (pw two (succ (baseExponent N))) := by
  intro b
  let j := cutoffExponent N
  have cut : Γ ⊢[PRAAx] le N (pw two j) := le_of_lt (lt_blog_all N)
  have e : Γ ⊢[PRAAx] le (j*two) (baseExponent N) := by
    ipra_le! with [le_base_pw (Γ := Γ) (a := cutoffExponent N) (e := num 6) (Common.one_le_succ (num 5))]
      using [j, baseExponent]
  have covered := le_trans (Common.mul_le_mul (le_trans conductor cut) cut)
    (le_congr ((pw_pow two j two).eqSymm.eqTrans (Common.pw_two (pw two j))) (.eqRefl _)
      (pw_le_pw_exp (by ipra_pos) e))
  exact least_cutoff_multiple_dyadic (baseExponent N) (q*N) (by ipra_pos) covered

/-- The complete dyadic interval fits under the 25th power of the
physical scale once the fixed numerical reserve is available. -/
theorem base_exponent_upper (a N : PTm n) (ha : Γ ⊢[PRAAx] le (num 62501) a)
    (hN : Γ ⊢[PRAAx] le N (pw (num 9) (pw a (num 4)))) :
    Γ ⊢[PRAAx] le (succ (baseExponent N)) (pw a (num 25)) := by
  let P := pw a (num 4)
  let Q := pw a (num 24)
  have hP : Γ ⊢[PRAAx] le one P := by ipra_pos [ha]
  have hQ : Γ ⊢[PRAAx] le one Q := by ipra_pos [ha]
  have nine : Γ ⊢[PRAAx] le (num 9) (pw two (num 4)) :=
    le_congr (.eqRefl _) (pw_numeral 2 4).eqSymm (by ipra_le! : Γ ⊢[PRAAx] le (num 9) (num 16))
  have cut := le_trans hN (le_congr (.eqRefl _) (pw_pow two (num 4) P) (pw_le_pw P nine))
  have j : Γ ⊢[PRAAx] le (cutoffExponent N) (num 5*P) := by
    ipra_le! with [blog_le_of_le_pw cut, hP] using [cutoffExponent]
  have read : Γ ⊢[PRAAx] pw (num 5*P) (num 6) ≐ num 15625*Q :=
    (pw_mul_bases (num 5) P (num 6)).eqTrans
      (congrMul (pw_numeral 5 6) ((pw_pow a (num 4) (num 6)).eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl a))))
  have expo : Γ ⊢[PRAAx] le (baseExponent N) (num 62500*Q) := by
    ipra_le! with [le_congr (.eqRefl _) read (pw_le_pw (num 6) j)] using [baseExponent]
  have rise : Γ ⊢[PRAAx] a*Q ≐ pw a (num 25) := (mul_comm a Q).eqTrans (pw_succ a (num 24)).eqSymm
  ipra_le! with [expo, hQ, mul_le_mul_right Q ha, rise]

/-- The log of the computed weight base covers the sixth power of
 the far logarithm and stays in the original near-scale allowance. -/
theorem weight_base_harmonic_logs (a M F q N : PTm n)
    (ha : Γ ⊢[PRAAx] le (num 62501) a) (hM : Γ ⊢[PRAAx] le one M)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le one N)
    (conductor : Γ ⊢[PRAAx] le q N)
    (upper : Γ ⊢[PRAAx] le N (pw (num 9) (pw a (num 4))))
    (round : Γ ⊢[PRAAx] le (two*(M*pw two (baseExponent N))) F) :
    let b := weightBase q N
    let L := logNum M F N
    let B := logNum M F b
    Γ ⊢[PRAAx] le (pw L (num 6)) (pw F (num 5)*B) ⋏ le B (pw a (num 25)*F) := by
  intro b L B
  let j := cutoffExponent N
  let P := pw j (num 6)
  let J := baseExponent N
  have NLog := (cutoff_log_dyadic_bounds M F N zero j hM
    (le_congr (pw_zero two).eqSymm (.eqRefl _) hN) (le_of_lt (lt_blog_all N))).andE₂
  have bWindow := weight_base_window q N hq hN conductor
  have bLog := cutoff_log_dyadic_bounds M F b J (succ J) hM bWindow.andE₂.andE₁ (le_of_lt bWindow.andE₂.andE₂)
  have hP : Γ ⊢[PRAAx] le one P := by ipra_pos
  have paid : Γ ⊢[PRAAx] le (P*F) B := by
    dsimp only [J, baseExponent, P, j] at bLog round ⊢
    ipra_le! with [bLog.andE₁, round, mul_le_mul_right F hP]
  have factor : Γ ⊢[PRAAx] pw (j*F) (num 6) ≐ pw F (num 5)*(P*F) :=
    (pw_mul_bases j F (num 6)).eqTrans
      ((congrMul (.eqRefl P) (pw_succ F (num 5))).eqTrans (by ipra_ring))
  exact .andI (le_trans (le_congr (.eqRefl _) factor (pw_le_pw (num 6) NLog))
    (mul_le_mul_left (pw F (num 5)) paid))
    (le_trans bLog.andE₂ (mul_le_mul_right F (base_exponent_upper a N ha upper)))

/-- One factorial horizon covers both harmonic logs and the absolute
rounding error at the lower end of the dyadic weight-base window. -/
def weightBaseHorizon (M N : PTm n) : PTm n := succ (M*pw two (succ (baseExponent N)))

theorem weight_base_logs (a M q N : PTm n)
    (ha : Γ ⊢[PRAAx] le (num 62501) a) (hM : Γ ⊢[PRAAx] le one M)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le one N)
    (conductor : Γ ⊢[PRAAx] le q N)
    (upper : Γ ⊢[PRAAx] le N (pw (num 9) (pw a (num 4)))) :
    let b := weightBase q N
    let H := weightBaseHorizon M N
    let F := fact H
    let L := logNum M F N
    let B := logNum M F b
    Γ ⊢[PRAAx] le one F ⋏ le (M*N) H ⋏ le (M*b) H ⋏
      le (pw L (num 6)) (pw F (num 5)*B) ⋏ le B (pw a (num 25)*F) := by
  intro b H F L B
  let j := cutoffExponent N
  let J := baseExponent N
  let S := M*pw two (succ J)
  have read : Γ ⊢[PRAAx] two*(M*pw two J) ≐ S :=
    (by ipra_ring : Γ ⊢[PRAAx] two*(M*pw two J) ≐ M*(pw two J*two)).eqTrans
      (congrMul (.eqRefl M) (pw_succ two J).eqSymm)
  have hFS : Γ ⊢[PRAAx] le one (fact S) := by ipra_pos
  have rounded : Γ ⊢[PRAAx] le (two*(M*pw two J)) F := le_congr read.eqSymm (.eqRefl _) (le_trans (le_succ_self S)
    (le_congr (Common.mul_one_right (succ S)) ((fact_succ S zero).eqTrans (mul_comm _ _)).eqSymm
      (mul_le_mul_left (succ S) hFS)))
  have exp : Γ ⊢[PRAAx] le j (succ J) := by
    ipra_le! with [le_base_pw (Γ := Γ) (a := cutoffExponent N) (e := num 6) (Common.one_le_succ (num 5))]
      using [j, J, baseExponent]
  have NWindow := le_trans (le_of_lt (lt_blog_all N)) (pw_le_pw_exp (by ipra_pos) exp)
  have bWindow := (weight_base_window q N hq hN conductor).andE₂.andE₂
  exact .andI (by ipra_pos) (.andI (le_trans (mul_le_mul_left M NWindow) (le_succ_self S))
    (.andI (le_trans (mul_le_mul_left M (le_of_lt bWindow)) (le_succ_self S))
      (weight_base_harmonic_logs a M F q N ha hM hq hN conductor upper rounded)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderAdmissibleMultiple
