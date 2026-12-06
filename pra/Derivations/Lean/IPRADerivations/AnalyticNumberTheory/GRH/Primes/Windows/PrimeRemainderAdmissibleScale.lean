import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowSignedTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RatioEndpoint
import IPRADerivations.Foundations.DyadicGain

/-! Read the elementary size comparisons for the selected window
in the near cutoff, far cutoff, and terminal level variables. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderAdmissibleScale

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper (scaled_dyadic_bounds)
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)

open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog blog_le_of_succ le_of_pw_two_lt_succ lt_blog_all)
open PrimeRemainderHarmonicBound (logNum)
open SignedGammaCubicWindowPayment (ceilingQuotient ceiling_quotient_le_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The selected dyadic lower endpoint pays the prescribed power of
the original near cutoff. -/
theorem near_power_le_far (a x N k e : PTm n)
    (hx : Γ ⊢[PRAAx] le x (pw a k))
    (ha : Γ ⊢[PRAAx] le (k*e) a)
    (hN : Γ ⊢[PRAAx] le (pw two (pw a two)) N) :
    Γ ⊢[PRAAx] le (pw x e) N := by
  have exponent : Γ ⊢[PRAAx] le (a*(k*e)) (pw a two) :=
    le_congr (.eqRefl _) (Common.pw_two a).eqSymm (mul_le_mul_left a ha)
  have near : Γ ⊢[PRAAx] le (pw x e) (pw a (k*e)) :=
    le_congr (.eqRefl _) (pw_pow a k e) (pw_le_pw e hx)
  have rate : Γ ⊢[PRAAx] le (pw a (k*e)) (pw two (a*(k*e))) :=
    le_congr (.eqRefl _) (pw_pow two a (k*e)) (pw_le_pw _ (amplitude_absorb a))
  exact le_trans near (le_trans rate (le_trans (pw_le_pw_exp (Common.one_le_succ one) exponent) hN))

/-- A level above the stated dyadic floor is larger than the prescribed
power of every ordinary cutoff in the selected window. -/
theorem far_power_le_level (a N b e : PTm n)
    (hN : Γ ⊢[PRAAx] le N (pw (num 9) (pw a (num 4))))
    (ha : Γ ⊢[PRAAx] le (num 4*e) (pw a (num 8)))
    (hb : Γ ⊢[PRAAx] le (pw two (pw a (num 12))) b) :
    Γ ⊢[PRAAx] le (pw N e) b := by
  let P := pw a (num 4)
  have nine : Γ ⊢[PRAAx] le (num 9) (pw two (num 4)) :=
    le_congr (.eqRefl _) (pw_numeral 2 4).eqSymm
      (le_of_eq_add (d := num 7) (by ipra_ring : Γ ⊢[PRAAx] num 16 ≐ num 9+num 7))
  have cut : Γ ⊢[PRAAx] le N (pw two (num 4*P)) :=
    le_trans hN (le_congr (.eqRefl _) (pw_pow two (num 4) P) (pw_le_pw P nine))
  have combine : Γ ⊢[PRAAx] P*pw a (num 8) ≐ pw a (num 12) :=
    (pw_add a (num 4) (num 8)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl a))
  have expo : Γ ⊢[PRAAx] le ((num 4*P)*e) (pw a (num 12)) :=
    le_congr (by ipra_ring) combine (mul_le_mul_left P ha)
  exact le_trans (le_congr (.eqRefl _) (pw_pow two (num 4*P) e) (pw_le_pw e cut))
    (le_trans (pw_le_pw_exp (Common.one_le_succ one) expo) hb)

/-- The rational level logarithm at most `4*a^24` satisfies the
original hundredth-power condition after clearing its denominator. -/
theorem level_log_power_le_near (a x logNumerator logDenominator : PTm n)
    (ha : Γ ⊢[PRAAx] le (num 4) a)
    (hx : Γ ⊢[PRAAx] le (pw a (num 2500)) x)
    (hLog : Γ ⊢[PRAAx] le logNumerator (num 4*pw a (num 24)*logDenominator)) :
    Γ ⊢[PRAAx] le (pw logNumerator (num 100)) (x*pw logDenominator (num 100)) := by
  let P := pw a (num 24)
  have linear : Γ ⊢[PRAAx] le (num 4*P) (pw a (num 25)) :=
    le_congr (.eqRefl _) ((mul_comm a P).eqTrans (pw_succ a (num 24)).eqSymm) (mul_le_mul_right P ha)
  have log : Γ ⊢[PRAAx] le logNumerator (pw a (num 25)*logDenominator) :=
    le_trans hLog (mul_le_mul_right logDenominator linear)
  have power : Γ ⊢[PRAAx] pw (pw a (num 25)) (num 100) ≐ pw a (num 2500) :=
    (pw_pow a (num 25) (num 100)).eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl a))
  exact le_trans (le_congr (.eqRefl _)
    ((pw_mul_bases (pw a (num 25)) logDenominator (num 100)).eqTrans
      (congrMul power (.eqRefl _))) (pw_le_pw (num 100) log))
    (mul_le_mul_right (pw logDenominator (num 100)) hx)

/-- Choose the least multiple of the ordinary cutoff at or above an
explicit integer threshold. -/
def leastCutoffMultiple (Y N : PTm n) : PTm n := N*ceilingQuotient Y N

theorem least_cutoff_multiple_bounds (Y N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let b := leastCutoffMultiple Y N
    Γ ⊢[PRAAx] dvd N b ⋏ le Y b ⋏ lt b (Y+N) := by
  intro b
  let q := ceilingQuotient Y N
  have p := Common.pos_of_one_le hN
  have dvd : Γ ⊢[PRAAx] dvd N b :=
    (congrAp2 remF (.eqRefl b) p).eqTrans (dvd_of_eq (congrMul p (.eqRefl q)))
  have lo := (ceiling_quotient_le_iff Y N q hN).iffMp (le_refl q)
  have hi : Γ ⊢[PRAAx] le b (Y+pred N) := Division.mul_quo_le p
  have strict : Γ ⊢[PRAAx] lt (Y+pred N) (Y+N) :=
    le_congr (add_succ Y (pred N)) (congrAdd (.eqRefl Y) p.eqSymm) (le_refl _)
  exact .andI dvd (.andI lo (lt_of_le_of_lt hi strict))

theorem least_cutoff_multiple_le (Y N k : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (covered : Γ ⊢[PRAAx] le Y (N*k)) :
    Γ ⊢[PRAAx] le (leastCutoffMultiple Y N) (N*k) :=
  mul_le_mul_left N ((ceiling_quotient_le_iff Y N k hN).iffMpr covered)

/-- The same cutoff multiple fits a one-bit dyadic window whenever the
cutoff is at most the lower endpoint. -/
theorem least_cutoff_multiple_dyadic (K N : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hUpper : Γ ⊢[PRAAx] le N (pw two K)) :
    let b := leastCutoffMultiple (pw two K) N
    Γ ⊢[PRAAx] dvd N b ⋏ le (pw two K) b ⋏ lt b (pw two (succ K)) := by
  intro b
  let T := pw two K
  have h := least_cutoff_multiple_bounds T N hN
  have top : Γ ⊢[PRAAx] le (T+N) (pw two (succ K)) :=
    le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] T+T ≐ T*two).eqTrans (pw_succ two K).eqSymm)
      (add_le_add_left T hUpper)
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (lt_of_lt_of_le h.andE₂.andE₂ top))

/-- An exact dyadic cutoff interval gives both finite harmonic
logarithm bounds on the original denominator. -/
theorem cutoff_log_dyadic_bounds (M F X K T : PTm n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hLower : Γ ⊢[PRAAx] le (pw two K) X)
    (hUpper : Γ ⊢[PRAAx] le X (pw two T)) :
    Γ ⊢[PRAAx] le (K*F) (two*logNum M F X+two*(M*pw two K)) ⋏
      le (logNum M F X) (T*F) := by
  let V := logNum M F X
  let base := S M F
  let high := S (M*X) F
  have hX := le_trans (pw_one_le (Common.one_le_succ one) K) hLower
  have spread := le_congr (Common.mul_one_right M) (.eqRefl _) (mul_le_mul_left M hX)
  have add : Γ ⊢[PRAAx] base+V ≐ high := (eq_add_of_le (S_mono F spread)).eqSymm
  have left := (scaled_dyadic_bounds M F K).andE₂.impE hM
  have larger := S_mono F (mul_le_mul_left M hLower)
  have low : Γ ⊢[PRAAx] le (two*base+K*F) (two*(base+V)+two*(M*pw two K)) :=
    le_trans left (le_congr (.eqRefl _) (congrAdd (congrMul (.eqRefl two) add.eqSymm) (.eqRefl _))
      (add_le_add_right (two*(M*pw two K)) (mul_le_mul_left two larger)))
  have top := le_trans (S_mono F (mul_le_mul_left M hUpper)) (scaled_dyadic_bounds M F T).andE₁
  have rhs : Γ ⊢[PRAAx] two*(base+V)+two*(M*pw two K) ≐
      two*V+two*(M*pw two K)+two*base := by ipra_ring
  exact .andI
    (le_of_add_le_add_right (le_congr (add_comm (two*base) (K*F)) rhs low))
    (le_of_add_le_add_right (le_congr ((add_comm V base).eqTrans add).eqSymm (add_comm base (T*F)) top))

/-- Choose the positive integer chart scale from an ordinary near
cutoff using its exact binary floor logarithm. -/
def chosenNearScale (x k : PTm n) : PTm n := pw two (quo (blog x) k)

theorem chosen_near_scale_bounds (x k R : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hr : Γ ⊢[PRAAx] le k R)
    (hx : Γ ⊢[PRAAx] le (pw two (k*R)) x) :
    let a := chosenNearScale x k
    Γ ⊢[PRAAx] le (pw two R) a ⋏ le (pw a k) x ⋏ lt x (pw a (succ k)) := by
  intro a
  let j := quo (blog x) k
  have twoPos : Γ ⊢[PRAAx] le one two := Common.one_le_succ one
  have xp : Γ ⊢[PRAAx] le one x := le_trans (pw_one_le twoPos _) hx
  have xup := lt_blog_all (Γ := Γ) x
  have logLower := le_of_pw_two_lt_succ (lt_of_le_of_lt hx xup)
  have kpos := Common.pos_of_one_le hk
  have hj : Γ ⊢[PRAAx] le R j := Division.le_quo_of_mul_le kpos logLower
  have size : Γ ⊢[PRAAx] le (pw two R) a := pw_le_pw_exp twoPos hj
  have lowExp : Γ ⊢[PRAAx] le (j*k) (blog x) :=
    le_congr (mul_comm k j) (.eqRefl _) (Division.mul_quo_le kpos)
  have low : Γ ⊢[PRAAx] le (pw a k) x :=
    le_congr (pw_pow two j k).eqSymm (.eqRefl x)
      (le_trans (pw_le_pw_exp twoPos lowExp) (blog_le_of_succ (Common.pos_of_one_le xp)))
  have extra : Γ ⊢[PRAAx] le (k*succ j) (j*succ k) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (k*j) (le_trans hr hj))
  have upperExp : Γ ⊢[PRAAx] le (succ (blog x)) (j*succ k) :=
    le_trans (Division.lt_mul_succ_quo kpos) extra
  have high : Γ ⊢[PRAAx] lt x (pw a (succ k)) :=
    lt_congr (.eqRefl x) (pw_pow two j (succ k)).eqSymm
      (lt_of_lt_of_le xup (pw_le_pw_exp twoPos upperExp))
  exact .andI size (.andI low high)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderAdmissibleScale
