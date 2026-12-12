import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootPowerCap

/-! Control of the original rounded radial samples when the cutoff grows. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootAmplitude

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def amplitude (p a d N : PTm n) : PTm n := pw N (num 3)*rootWeight p a d N

private theorem power_eq {a b v w : PTm n} (ha : Γ ⊢[PRAAx] a ≐ b) (hv : Γ ⊢[PRAAx] v ≐ w) :
    Γ ⊢[PRAAx] pw a v ≐ pw b w := congrAp2 powF hv ha

private theorem root_test_above (p a d N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (pw (unit p) d) (pw (succ (rootWeight p a d N)) d*pw N a) := by
  ipra_rcases lt_or_le (rootWeight p a d N) (unit p) as hlt | hge with [hN]
  · ipra_le! with [le_of_lt (rw_spec_gt p a d N hlt), pw_pow two p d] using [unit]
  · have w := pw_le_pw d (le_trans hge (le_succ_self _))
    ipra_le! with [w, pw_one_le hN a]

private theorem amplitude_power_encloses (p a d N : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a (num 3*d)) :
    let c := monus (num 3*d) a
    let A := amplitude p a d N
    Γ ⊢[PRAAx] le (pw A d) (pw (unit p) d*pw N c) ⋏
      le (pw (unit p) d*pw N c) (pw (A+pw N (num 3)) d) := by
  intro c A
  let w := rootWeight p a d N
  have gap : Γ ⊢[PRAAx] a+c ≐ num 3*d := (eq_add_of_le ha).eqSymm
  have cube : Γ ⊢[PRAAx] pw (pw N (num 3)) d ≐ pw N a*pw N c :=
    (pw_pow N (num 3) d).eqTrans ((power_eq (.eqRefl _) gap.eqSymm).eqTrans (pw_add N a c))
  have clear (v : PTm n) : Γ ⊢[PRAAx] pw (pw N (num 3)*v) d ≐ pw N c*(pw v d*pw N a) :=
    (pw_mul_bases (pw N (num 3)) v d).eqTrans ((congrMul cube (.eqRefl _)).eqTrans (by ipra_ring))
  refine .andI ?_ ?_
  · dsimp only [A, amplitude, w]
    ipra_le! with [clear w, pw_pow two p d, mul_le_mul_left (pw N c) (rw_spec_le p a d N hd)] using [unit]
  · have cl := (clear (succ w)).eqSymm.eqTrans (power_eq (mul_succ (pw N (num 3)) w) (.eqRefl _))
    dsimp only [A, amplitude, w]
    ipra_le! with [cl, mul_le_mul_left (pw N c) (root_test_above p a d N hN)]

private theorem power_le_cancel {A B d : PTm n} (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] le (pw A d) (pw B d)) : Γ ⊢[PRAAx] le A B :=
  let ds := Common.pos_of_one_le hd
  AnalyticNumberTheory.PowerCleared.pw_le_cancel
    (le_congr (power_eq (.eqRefl _) ds) (power_eq (.eqRefl _) ds) h)

/-- Multiplying by the cubic scale makes the radial power nondecreasing,
up to one rounding unit of the later cubic sample. -/
theorem amplitude_le_later_add_rounding (p a d N M : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) (ha : Γ ⊢[PRAAx] le a (num 3*d)) :
    Γ ⊢[PRAAx] le (amplitude p a d N) (amplitude p a d M+pw M (num 3)) := by
  have h1 := (amplitude_power_encloses p a d N hd hN ha).andE₁
  have h2 := (amplitude_power_encloses p a d M hd (by ipra_le! with [hN, hNM]) ha).andE₂
  exact power_le_cancel hd (by
    ipra_le! with [h1, h2, mul_le_mul_left (pw (unit p) d) (pw_le_pw (monus (num 3*d) a) hNM)])

/-- A rational upper power comparison at any integral exponent ratio
bounds the change of the actual cubic-scaled radical, with one rounding unit. -/
theorem amplitude_le_of_scaled_power (p a d N M W Z m k : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le one m)
    (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) (ha : Γ ⊢[PRAAx] le a (num 3*d))
    (exponent : Γ ⊢[PRAAx] le (m*monus (num 3*d) a) (k*d))
    (slope : Γ ⊢[PRAAx] le (pw W m*pw M k) (pw Z m*pw N k)) :
    Γ ⊢[PRAAx] le (W*amplitude p a d M) (Z*(amplitude p a d N+pw N (num 3))) := by
  let c := monus (num 3*d) a
  let e := monus (k*d) (m*c)
  let A := amplitude p a d M
  let B := amplitude p a d N+pw N (num 3)
  let U := pw (unit p) d
  let P := pw W d
  let Q := pw Z d
  let Y := pw N c
  have gap : Γ ⊢[PRAAx] m*c+e ≐ k*d := (eq_add_of_le exponent).eqSymm
  have raised (D K : PTm n) : Γ ⊢[PRAAx] pw (pw D m*pw K k) d ≐ pw (pw D d*pw K c) m*pw K e := by
    have re : Γ ⊢[PRAAx] pw (pw D m) d ≐ pw (pw D d) m :=
      (pw_pow D m d).eqTrans ((power_eq (.eqRefl _) (mul_comm m d)).eqTrans (pw_pow D d m).eqSymm)
    have rk : Γ ⊢[PRAAx] pw (pw K k) d ≐ pw (pw K c) m*pw K e :=
      (pw_pow K k d).eqTrans ((power_eq (.eqRefl _) gap.eqSymm).eqTrans
        ((pw_add K (m*c) e).eqTrans (congrMul
          ((power_eq (.eqRefl _) (mul_comm m c)).eqTrans (pw_pow K c m).eqSymm) (.eqRefl _))))
    exact (pw_mul_bases (pw D m) (pw K k) d).eqTrans ((congrMul re rk).eqTrans
      ((mul_assoc _ _ _).eqSymm.eqTrans (congrMul (pw_mul_bases (pw D d) (pw K c) m).eqSymm (.eqRefl _))))
  have order := le_congr (raised W M) (raised Z N) (pw_le_pw d slope)
  have share : Γ ⊢[PRAAx] le (pw N e*pw (P*pw M c) m) (pw N e*pw (Q*Y) m) := by
    ipra_le! with [order, mul_le_mul_left (pw (P*pw M c) m) (pw_le_pw e hNM)]
  have pCompare := power_le_cancel hm (Common.mul_cancel_le (by ipra_pos) share)
  have before := (amplitude_power_encloses p a d M hd (by ipra_le! with [hN, hNM]) ha).andE₁
  have after := (amplitude_power_encloses p a d N hd hN ha).andE₂
  have left := mul_le_mul_left Y (mul_le_mul_left P before)
  have mid := mul_le_mul_left (U*Y) pCompare
  have right := mul_le_mul_left Y (mul_le_mul_left Q after)
  have chain : Γ ⊢[PRAAx] le (Y*(P*pw A d)) (Y*(Q*pw B d)) := by ipra_le! with [left, mid, right]
  exact power_le_cancel hd (by
    ipra_le! with [Common.mul_cancel_le (by ipra_pos) chain, pw_mul_bases W A d, pw_mul_bases Z B d])

/-- The rounded radial amplitude rises by at most the increment of the
cubic scale times the earlier reciprocal-power numerator. -/
theorem amplitude_increment_le (p a d N M : PTm n) (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le (amplitude p a d M)
      (amplitude p a d N+monus (pw M (num 3)) (pw N (num 3))*rootWeight p a d N) := by
  have mono := mul_le_mul_left (pw M (num 3)) (rw_anti p a d hNM)
  have diff := eq_add_of_le (pw_le_pw (num 3) hNM)
  unfold amplitude
  ipra_le! with [mono, diff]

/-- The rounded radial factor, multiplied by its base once, is
nonincreasing up to one rounding unit when the inverse exponent is at least one. -/
theorem weight_times_base_le_earlier_add_rounding (p a d N M : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) (ha : Γ ⊢[PRAAx] le d a) :
    Γ ⊢[PRAAx] le (M*rootWeight p a d M) (N*rootWeight p a d N+N) := by
  let u := rootWeight p a d M
  let v := rootWeight p a d N
  let c := monus a d
  have gap : Γ ⊢[PRAAx] d+c ≐ a := (eq_add_of_le ha).eqSymm
  have cleared (K w : PTm n) : Γ ⊢[PRAAx] pw (K*w) d*pw K c ≐ pw w d*pw K a :=
    (congrMul (pw_mul_bases K w d) (.eqRefl _)).eqTrans ((by ipra_ring : Γ ⊢[PRAAx]
      (pw K d*pw w d)*pw K c ≐ pw w d*(pw K d*pw K c)).eqTrans
      (congrMul (.eqRefl _) ((pw_add K d c).eqSymm.eqTrans (power_eq (.eqRefl _) gap))))
  have atM := le_congr (cleared M u).eqSymm (pw_pow two p d).eqSymm (rw_spec_le p a d M hd)
  have atN := le_congr (.eqRefl _) (cleared N (succ v)).eqSymm (root_test_above p a d N hN)
  have order : Γ ⊢[PRAAx] le (pw N c*pw (M*u) d) (pw N c*pw (N*succ v) d) := by
    ipra_le! with [mul_le_mul_left (pw (M*u) d) (pw_le_pw c hNM), atM, atN] using [unit]
  exact le_congr (.eqRefl _) (mul_succ N v) (power_le_cancel hd (Common.mul_cancel_le (by ipra_pos) order))

/-- The change of the actual amplitude is controlled by the quadratic
increment, at the earlier radial factor and its actual rounding scale. -/
theorem amplitude_increment_quadratic (p a d N M : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) (ha : Γ ⊢[PRAAx] le d a) :
    Γ ⊢[PRAAx] le (amplitude p a d M)
      (amplitude p a d N+monus (M*M) (N*N)*(N*rootWeight p a d N)+(M*M)*N) := by
  have cube (K : PTm n) : Γ ⊢[PRAAx] pw K (num 3) ≐ (K*K)*K :=
    (pw_succ K two).eqTrans (congrMul (Common.pw_two K) (.eqRefl _))
  have base := mul_le_mul_left (M*M) (weight_times_base_le_earlier_add_rounding p a d N M hd hN hNM ha)
  have sq := eq_add_of_le (Common.mul_le_mul hNM hNM)
  unfold amplitude
  ipra_le! with [cube M, cube N, sq, base]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootAmplitude
