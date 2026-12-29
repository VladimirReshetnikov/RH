import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScheduleGuardsHorizon
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScheduleGuardsFactorial
import IPRADerivations.Foundations.PowerTactics

/-!
# The polar side and the product side of one stage from the schedule

`PoleSumFactor.polarSide` and `PoleSumFactor.productSide` are the inputs of the weighted pole sum
and of the truncated product at a stage `t`, for the demand `k` of the stage `t+1`. With
`p = D(t,k,x)`, `d' = deg(k)`, `d = deg(p)` (`deg(p) = ⌊p/5⌋ ∸ 1`), `A = polarRadius`,
`C = polarCap` (`A ≤ C`):

  polar side:    the separations of `ctr(t,x)`, `ctr(t+1,x)`;   `C ≤ Ag`;
                 `A·2^(k+4+b) ≤ e·2^(d+1)`;   `A·2^(k+4+b) ≤ e·J^(d'+1)`;
  product side:  `2(Ag+Ah) ≤ 2^b`;   `d·Ag·Ah·2^(k+4) ≤ 2^(d+1)`;
                 `d'·Ag·Ah·2^(k+4) ≤ 64^(d'+1)`;   `Ag·Ah+1 ≤ cap(t,x)`.

For the demand program `D = demand cap' extra` of `ActualScheduleClock` one has `2k ≤ d+1` and
`5(d'+1) ≤ k ≤ 5(d'+1)+4`, so `2^(k+4+b) ≤ 2^(b+4)·2^k` against `2^(d+1) ≥ 2^k·2^k`, and
`2^(k+4+b) ≤ 32^(d'+1)·2^(b+8)` against `J^(d'+1) ≥ 64^(d'+1)`.

* `polar_side_at_stage`: `polarSide` from the two separations, `C ≤ Ag`, `1 ≤ e`, **`64 ≤ J`**, and a
  threshold `n1` with `Ag·2^(b+8) ≤ 2^n1`, `1 ≤ n1`, `5·n1 ≤ k`;
* `product_side_at_stage`: `productSide` from `2(Ag+Ah) ≤ 2^b`, `Ag·Ah+1 ≤ cap(t,x)`, and a
  threshold `n2` with `2·256·Ag·Ah ≤ 2^n2`, `1 ≤ n2`, `10·n2 ≤ k`
  (`ScheduleGuardsFactorial.linear_le_dyadic`: `m·C ≤ 2^m` for `2C ≤ 2^c`, `2c ≤ m`).

Not proved here: the two separations (`PoleSumChart.polarApart`) of the centres from the poles;
`C ≤ Ag`; `1 ≤ e`; `64 ≤ J` (the endpoint has only `2 ≤ J`; `ModelJoinStage.reach_small` allows
`J = 512`); `2(Ag+Ah) ≤ 2^b`; `Ag·Ah+1 ≤ cap(t,x)`; the thresholds. All are named arguments.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScheduleGuardsSides

open_ipra
open ActualScheduleClock (demand degreeProgram)
open PoleSumChart (polarApart polarRadius polarCap)
open PoleSumFactor (polarSide productSide)
open ScheduleGuardsHorizon (degree_upper degree_floor degree_demand_lower)
open ScheduleGuardsFactorial (one_le_two linear_le_dyadic)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `polarRadius ≤ polarCap`. -/
theorem polar_radius_le_cap (Ru Rt F M : PTm n) :
    Γ ⊢[PRAAx] le (polarRadius Ru Rt F M) (polarCap Ru Rt F M) := by
  ipra_le! using [polarRadius, polarCap]

/-! ### The polar side -/

/-- `A·2^(k+4+b) ≤ e·2^M` if `A ≤ Ag`, `Ag·2^(b+4) ≤ 2^k`, `2k ≤ M`, `1 ≤ e`. -/
theorem polar_high (A Ag e b k M : PTm n) (hA : Γ ⊢[PRAAx] le A Ag) (he : Γ ⊢[PRAAx] le one e)
    (hC : Γ ⊢[PRAAx] le (Ag*pw two (b+num 4)) (pw two k)) (hM : Γ ⊢[PRAAx] le (two*k) M) :
    Γ ⊢[PRAAx] le (A*pw two (succ (succ (k+two)+b))) (e*pw two M) :=
  le_trans (by ipra_pow_le with [hA] : Γ ⊢[PRAAx] le _ ((Ag*pw two (b+num 4))*pw two k))
    (le_trans (mul_le_mul_right (pw two k) hC) (by ipra_pow_le with [he, hM]))

/-- `A·2^(k+4+b) ≤ e·J^m` if `A ≤ Ag`, `Ag·2^(b+8) ≤ 2^m`, `k ≤ 5m+4`, `64 ≤ J`, `1 ≤ e`. -/
theorem polar_low (A Ag e J b k m : PTm n) (hA : Γ ⊢[PRAAx] le A Ag) (he : Γ ⊢[PRAAx] le one e)
    (hJ : Γ ⊢[PRAAx] le (num 64) J) (hC : Γ ⊢[PRAAx] le (Ag*pw two (b+num 8)) (pw two m))
    (hk : Γ ⊢[PRAAx] le k (num 5*m+num 4)) :
    Γ ⊢[PRAAx] le (A*pw two (succ (succ (k+two)+b))) (e*pw J m) :=
  le_trans (by ipra_pow_le with [hA, hk] : Γ ⊢[PRAAx] le _ (pw (num 32) m*(Ag*pw two (b+num 8))))
    (le_trans (mul_le_mul_left _ hC)
      (le_trans (le_congr (pw_mul_bases (num 32) two m) (.eqRefl _)
        (pw_le_pw m (by ipra_le! with [hJ] : Γ ⊢[PRAAx] le (num 32*two) J)))
        (PowerTactics.pt_mul_le_mul_right_one _ he)))

/-- **The polar side at one stage**, from the separations and a lower bound of the demand. -/
theorem polar_side_at_stage (rb r0 Ru Rt : PTm 1) (ctr : PTm 2) (cap : PTm 2) (extra : PTm 3)
    (e F M J Ag b n1 t k x : PTm n)
    (far : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x) (inst2 ctr t x) e F)
    (far' : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst2 ctr (succ t) x) e F)
    (hAg : Γ ⊢[PRAAx] le (polarCap (inst1 Ru x) (inst1 Rt x) F M) Ag)
    (he : Γ ⊢[PRAAx] le one e) (hJ : Γ ⊢[PRAAx] le (num 64) J)
    (hC : Γ ⊢[PRAAx] le (Ag*pw two (b+num 8)) (pw two n1))
    (hn1 : Γ ⊢[PRAAx] le one n1) (hk : Γ ⊢[PRAAx] le (num 5*n1) k) :
    Γ ⊢[PRAAx] polarSide rb r0 Ru Rt ctr (demand cap extra) e F M J Ag b t k x := by
  have hk5 : Γ ⊢[PRAAx] le (num 5) k := by ipra_le! with [hk, hn1]
  have hA := le_trans (polar_radius_le_cap (Γ := Γ) (inst1 Ru x) (inst1 Rt x) F M) hAg
  exact .andI far (.andI far' (.andI hAg (.andI
    (polar_high _ Ag e b k _ hA he
      (le_trans (mul_le_mul_left Ag (pw_le_pw_exp one_le_two (by ipra_le!)))
        (le_trans hC (pw_le_pw_exp one_le_two (by ipra_le! with [hk]))))
      (degree_demand_lower cap extra t k x))
    (polar_low _ Ag e J b k _ hA he hJ
      (le_trans hC (pw_le_pw_exp one_le_two (degree_floor (succ t) k x n1 hk5 hk)))
      (degree_upper (succ t) k x hk5)))))

/-! ### The product side -/

/-- `d·G·2^(k+4) ≤ 2^(d+1)` if `2·32·G ≤ 2^c`, `2c ≤ k` and `2k ≤ d+1`. -/
theorem product_high (d G c k : PTm n) (hC : Γ ⊢[PRAAx] le (two*(num 32*G)) (pw two c))
    (hc : Γ ⊢[PRAAx] le (two*c) k) (hM : Γ ⊢[PRAAx] le (two*k) (succ d)) :
    Γ ⊢[PRAAx] le (monus (d+d) d*G*pw two (succ (succ (k+two)))) ((one*one)*pw two (succ d)) := by
  have e := eq_add_of_le (by ipra_le! with [hM] : Γ ⊢[PRAAx] le k (succ d))
  have hkr : Γ ⊢[PRAAx] le k (monus (succ d) k) := by ipra_le! with [hM, e]
  exact le_congr (congrMul (congrMul (add_monus' d d).eqSymm (.eqRefl G)) (.eqRefl _)) (.eqRefl _)
    (le_trans (mul_le_mul_right _ (mul_le_mul_right G
        (by ipra_le! with [e, hkr] : Γ ⊢[PRAAx] le d (two*monus (succ d) k))))
      (le_trans (by ipra_pow_le : Γ ⊢[PRAAx] le _ ((monus (succ d) k*(num 32*G))*pw two k))
        (le_trans (mul_le_mul_right (pw two k) (linear_le_dyadic (num 32*G) c (monus (succ d) k) hC (le_trans hc hkr)))
          (by ipra_pow_le with [e]))))

/-- `d'·G·2^(k+4) ≤ 64^(d'+1)` if `2·256·G ≤ 2^c`, `2c ≤ d'+1` and `k ≤ 5(d'+1)+4`. -/
theorem product_low (d' G c k : PTm n) (hC : Γ ⊢[PRAAx] le (two*(num 256*G)) (pw two c))
    (hc : Γ ⊢[PRAAx] le (two*c) (succ d')) (hk : Γ ⊢[PRAAx] le k (num 5*succ d'+num 4)) :
    Γ ⊢[PRAAx] le (monus (d'+d') d'*G*pw two (succ (succ (k+two))))
      ((one*one)*pw (num 64) (succ d')) :=
  le_congr (congrMul (congrMul (add_monus' d' d').eqSymm (.eqRefl G)) (.eqRefl _)) (.eqRefl _)
    (le_trans (by ipra_pow_le with [hk, le_succ_self (Γ := Γ) d'] :
        Γ ⊢[PRAAx] le _ ((succ d'*(num 256*G))*pw (num 32) (succ d')))
      (le_trans (mul_le_mul_right _ (linear_le_dyadic (num 256*G) c (succ d') hC hc)) (by ipra_pow_le)))

/-- **The product side at one stage**, from a lower bound of the demand. -/
theorem product_side_at_stage (cap : PTm 2) (cap' : PTm 2) (extra : PTm 3)
    (Ag Ah b n2 t k x : PTm n)
    (hb : Γ ⊢[PRAAx] le (two*(Ag+Ah)) (pw two b))
    (hcap : Γ ⊢[PRAAx] le (Ag*Ah+one) (inst2 cap t x))
    (hC : Γ ⊢[PRAAx] le (two*(num 256*(Ag*Ah))) (pw two n2))
    (hn2 : Γ ⊢[PRAAx] le one n2) (hk : Γ ⊢[PRAAx] le (num 10*n2) k) :
    Γ ⊢[PRAAx] productSide cap (demand cap' extra) Ag Ah b t k x := by
  have hk5 : Γ ⊢[PRAAx] le (num 5) k := by ipra_le! with [hk, hn2]
  exact .andI hb (.andI
    (product_high _ (Ag*Ah) n2 k (le_trans (by ipra_le!) hC) (by ipra_le! with [hk])
      (degree_demand_lower cap' extra t k x))
    (.andI (product_low _ (Ag*Ah) n2 k hC
      (degree_floor (succ t) k x (two*n2) hk5 (by ipra_le! with [hk]))
      (degree_upper (succ t) k x hk5)) hcap))

#print axioms polar_side_at_stage
#print axioms product_side_at_stage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScheduleGuardsSides
