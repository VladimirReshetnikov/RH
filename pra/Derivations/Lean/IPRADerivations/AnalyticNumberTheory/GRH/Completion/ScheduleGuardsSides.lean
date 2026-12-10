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
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open ActualScheduleClock (demand degreeProgram)
open PoleSumChart (polarApart polarRadius polarCap)
open PoleSumFactor (polarSide productSide)
open ScheduleGuardsHorizon (degree_lower degree_upper degree_floor degree_demand_lower)
open ScheduleGuardsFactorial (one_le_two le_mul_of_one_le dyadic_low linear_le_dyadic)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `polarRadius ≤ polarCap`. -/
theorem polar_radius_le_cap (Ru Rt F M : PTm n) :
    Γ ⊢[PRAAx] le (polarRadius Ru Rt F M) (polarCap Ru Rt F M) := by
  unfold polarRadius polarCap
  ipra_le!

/-! ### The polar side -/

/-- `A·2^(k+4+b) ≤ e·2^M` if `A ≤ Ag`, `Ag·2^(b+4) ≤ 2^k`, `2k ≤ M`, `1 ≤ e`. -/
theorem polar_high (A Ag e b k M : PTm n) (hA : Γ ⊢[PRAAx] le A Ag) (he : Γ ⊢[PRAAx] le one e)
    (hC : Γ ⊢[PRAAx] le (Ag*pw two (b+num 4)) (pw two k)) (hM : Γ ⊢[PRAAx] le (two*k) M) :
    Γ ⊢[PRAAx] le (A*pw two (succ (succ (k+two)+b))) (e*pw two M) := by
  have eE : Γ ⊢[PRAAx] pw two (succ (succ (k+two)+b)) ≐ pw two (b+num 4)*pw two k :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] succ (succ (k+two)+b) ≐ (b+num 4)+k) (.eqRefl two)).eqTrans
      (pw_add two (b+num 4) k)
  have i : Γ ⊢[PRAAx] le (A*(pw two (b+num 4)*pw two k)) (pw two k*pw two k) :=
    le_trans (mul_le_mul_right _ hA)
      (le_congr (mul_assoc Ag (pw two (b+num 4)) (pw two k)) (.eqRefl _) (mul_le_mul_right (pw two k) hC))
  have j : Γ ⊢[PRAAx] le (pw two k*pw two k) (pw two M) :=
    le_congr (pw_add two k k) (.eqRefl _) (pw_le_pw_exp one_le_two (by ipra_le! with [hM]))
  exact le_trans (le_congr (congrMul (.eqRefl A) eE.eqSymm) (.eqRefl _) (le_trans i j))
    (le_mul_of_one_le e _ he)

/-- `A·2^(k+4+b) ≤ e·J^m` if `A ≤ Ag`, `Ag·2^(b+8) ≤ 2^m`, `k ≤ 5m+4`, `64 ≤ J`, `1 ≤ e`. -/
theorem polar_low (A Ag e J b k m : PTm n) (hA : Γ ⊢[PRAAx] le A Ag) (he : Γ ⊢[PRAAx] le one e)
    (hJ : Γ ⊢[PRAAx] le (num 64) J) (hC : Γ ⊢[PRAAx] le (Ag*pw two (b+num 8)) (pw two m))
    (hk : Γ ⊢[PRAAx] le k (num 5*m+num 4)) :
    Γ ⊢[PRAAx] le (A*pw two (succ (succ (k+two)+b))) (e*pw J m) := by
  have dl := dyadic_low (Γ := Γ) (succ (succ (k+two)+b)) m (b+num 8) (by ipra_le! with [hk])
  have i1 : Γ ⊢[PRAAx] le (A*pw two (succ (succ (k+two)+b))) (Ag*(pw (num 32) m*pw two (b+num 8))) :=
    Common.mul_le_mul hA dl
  have i2 : Γ ⊢[PRAAx] le (pw (num 32) m*(Ag*pw two (b+num 8))) (pw (num 32) m*pw two m) :=
    mul_le_mul_left _ hC
  have i3 : Γ ⊢[PRAAx] le (pw (num 32) m*pw two m) (pw J m) :=
    le_congr (pw_mul_bases (num 32) two m) (.eqRefl _)
      (pw_le_pw m (by ipra_le! with [hJ] : Γ ⊢[PRAAx] le (num 32*two) J))
  exact le_trans i1 (le_trans (le_congr (by ipra_ring) (.eqRefl _) i2)
    (le_trans i3 (le_mul_of_one_le e _ he)))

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
  have hm := degree_floor (Γ := Γ) (succ t) k x n1 hk5 hk
  have hku := degree_upper (Γ := Γ) (succ t) k x hk5
  have hM := degree_demand_lower (Γ := Γ) cap extra t k x
  have hC4 : Γ ⊢[PRAAx] le (Ag*pw two (b+num 4)) (pw two k) :=
    le_trans (mul_le_mul_left Ag (pw_le_pw_exp one_le_two
        (by ipra_le! : Γ ⊢[PRAAx] le (b+num 4) (b+num 8))))
      (le_trans hC (pw_le_pw_exp one_le_two (by ipra_le! with [hk])))
  have c4 := polar_high (polarRadius (inst1 Ru x) (inst1 Rt x) F M) Ag e b k
    (succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)) hA he hC4 hM
  have c5 := polar_low (polarRadius (inst1 Ru x) (inst1 Rt x) F M) Ag e J b k
    (succ (inst3 degreeProgram (succ t) k x)) hA he hJ
    (le_trans hC (pw_le_pw_exp one_le_two hm)) hku
  unfold polarSide
  exact .andI far (.andI far' (.andI hAg (.andI c4 c5)))

/-! ### The product side -/

/-- `d·G·2^(k+4) ≤ 2^(d+1)` if `2·32·G ≤ 2^c`, `2c ≤ k` and `2k ≤ d+1`. -/
theorem product_high (d G c k : PTm n) (hC : Γ ⊢[PRAAx] le (two*(num 32*G)) (pw two c))
    (hc : Γ ⊢[PRAAx] le (two*c) k) (hM : Γ ⊢[PRAAx] le (two*k) (succ d)) :
    Γ ⊢[PRAAx] le (monus (d+d) d*G*pw two (succ (succ (k+two)))) ((one*one)*pw two (succ d)) := by
  have hkM : Γ ⊢[PRAAx] le k (succ d) := by ipra_le! with [hM]
  have e := eq_add_of_le hkM
  have hkr : Γ ⊢[PRAAx] le k (monus (succ d) k) := by ipra_le! with [hM, e]
  have lin := linear_le_dyadic (num 32*G) c (monus (succ d) k) hC (le_trans hc hkr)
  have hdr : Γ ⊢[PRAAx] le d (two*monus (succ d) k) := by ipra_le! with [e, hkr]
  have pwM : Γ ⊢[PRAAx] pw two (succ d) ≐ pw two k*pw two (monus (succ d) k) :=
    (congrAp2 powF e (.eqRefl two)).eqTrans (pw_add two k (monus (succ d) k))
  have eE : Γ ⊢[PRAAx] pw two (succ (succ (k+two))) ≐ num 16*pw two k :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] succ (succ (k+two)) ≐ num 4+k) (.eqRefl two)).eqTrans
      ((pw_add two (num 4) k).eqTrans
        (congrMul (show Γ ⊢[PRAAx] pw two (num 4) ≐ num 16 from pw_numeral 2 4) (.eqRefl _)))
  have i0 : Γ ⊢[PRAAx] le (d*G*(num 16*pw two k)) ((two*monus (succ d) k)*G*(num 16*pw two k)) :=
    mul_le_mul_right _ (mul_le_mul_right G hdr)
  have i1 : Γ ⊢[PRAAx] le ((monus (succ d) k*(num 32*G))*pw two k)
      (pw two (monus (succ d) k)*pw two k) := mul_le_mul_right (pw two k) lin
  have tot : Γ ⊢[PRAAx] le (d*G*(num 16*pw two k)) (pw two (succ d)) :=
    le_trans i0 (le_congr (by ipra_ring) ((mul_comm _ _).eqTrans pwM.eqSymm) i1)
  exact le_congr (congrMul (congrMul (add_monus' d d).eqSymm (.eqRefl G)) eE.eqSymm)
    (by ipra_ring : Γ ⊢[PRAAx] pw two (succ d) ≐ (one*one)*pw two (succ d)) tot

/-- `d'·G·2^(k+4) ≤ 64^(d'+1)` if `2·256·G ≤ 2^c`, `2c ≤ d'+1` and `k ≤ 5(d'+1)+4`. -/
theorem product_low (d' G c k : PTm n) (hC : Γ ⊢[PRAAx] le (two*(num 256*G)) (pw two c))
    (hc : Γ ⊢[PRAAx] le (two*c) (succ d')) (hk : Γ ⊢[PRAAx] le k (num 5*succ d'+num 4)) :
    Γ ⊢[PRAAx] le (monus (d'+d') d'*G*pw two (succ (succ (k+two))))
      ((one*one)*pw (num 64) (succ d')) := by
  have lin := linear_le_dyadic (num 256*G) c (succ d') hC hc
  have dl := dyadic_low (Γ := Γ) (succ (succ (k+two))) (succ d') (num 8) (by ipra_le! with [hk])
  have i0 : Γ ⊢[PRAAx] le (d'*G*pw two (succ (succ (k+two))))
      (succ d'*G*(pw (num 32) (succ d')*pw two (num 8))) :=
    Common.mul_le_mul (mul_le_mul_right G (le_succ_self d')) dl
  have e8 : Γ ⊢[PRAAx] succ d'*G*(pw (num 32) (succ d')*pw two (num 8)) ≐
      (succ d'*(num 256*G))*pw (num 32) (succ d') :=
    (congrMul (.eqRefl _) (congrMul (.eqRefl _)
      (show Γ ⊢[PRAAx] pw two (num 8) ≐ num 256 from pw_numeral 2 8))).eqTrans (by ipra_ring)
  have i1 : Γ ⊢[PRAAx] le ((succ d'*(num 256*G))*pw (num 32) (succ d'))
      (pw two (succ d')*pw (num 32) (succ d')) := mul_le_mul_right _ lin
  have i2 : Γ ⊢[PRAAx] le (pw two (succ d')*pw (num 32) (succ d')) (pw (num 64) (succ d')) :=
    le_congr (pw_mul_bases two (num 32) (succ d')) (.eqRefl _)
      (pw_le_pw (succ d') (by ipra_le! : Γ ⊢[PRAAx] le (two*num 32) (num 64)))
  have tot := le_trans i0 (le_trans (le_congr e8.eqSymm (.eqRefl _) i1) i2)
  exact le_congr (congrMul (congrMul (add_monus' d' d').eqSymm (.eqRefl G)) (.eqRefl _))
    (by ipra_ring : Γ ⊢[PRAAx] pw (num 64) (succ d') ≐ (one*one)*pw (num 64) (succ d')) tot

/-- **The product side at one stage**, from a lower bound of the demand. -/
theorem product_side_at_stage (cap : PTm 2) (cap' : PTm 2) (extra : PTm 3)
    (Ag Ah b n2 t k x : PTm n)
    (hb : Γ ⊢[PRAAx] le (two*(Ag+Ah)) (pw two b))
    (hcap : Γ ⊢[PRAAx] le (Ag*Ah+one) (inst2 cap t x))
    (hC : Γ ⊢[PRAAx] le (two*(num 256*(Ag*Ah))) (pw two n2))
    (hn2 : Γ ⊢[PRAAx] le one n2) (hk : Γ ⊢[PRAAx] le (num 10*n2) k) :
    Γ ⊢[PRAAx] productSide cap (demand cap' extra) Ag Ah b t k x := by
  have hk5 : Γ ⊢[PRAAx] le (num 5) k := by ipra_le! with [hk, hn2]
  have hku := degree_upper (Γ := Γ) (succ t) k x hk5
  have hm := degree_floor (Γ := Γ) (succ t) k x (two*n2) hk5 (by ipra_le! with [hk])
  have hM := degree_demand_lower (Γ := Γ) cap' extra t k x
  have hC32 : Γ ⊢[PRAAx] le (two*(num 32*(Ag*Ah))) (pw two n2) := le_trans (by ipra_le!) hC
  have c2 := product_high (inst3 degreeProgram t (ap3 (demand cap' extra) t k x) x) (Ag*Ah) n2 k hC32
    (by ipra_le! with [hk]) hM
  have c3 := product_low (inst3 degreeProgram (succ t) k x) (Ag*Ah) n2 k hC hm hku
  unfold productSide
  exact .andI hb (.andI c2 (.andI c3 hcap))

#print axioms polar_side_at_stage
#print axioms product_side_at_stage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScheduleGuardsSides
