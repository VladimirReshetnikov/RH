import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SlackScheduleProgram

/-!
# The truncation guard on the schedule with the Taylor slack

Notation as in `ChartRecentringGuard` and `SlackScheduleProgram`. The truncation guard
`WideCapOverlap.truncationGuard d d' B k` is `(d+1)^2 (B+1) 2^(k+3) ≤ 2^(7(d'+1))`. On the schedule
with the slack `taylorSlack cap g ℓ` the half degree is
`m = 131081 k + 130816 b₃ + 256 b₄ + 785411 + E` with `E = 16 c + ℓ(x)` (`slackOffset`,
`SlackScheduleProgram.half_degree_closed`), so `d + 1 = 2m` is about `2.6 · 10^5 k`: the guard pays
`2 log₂ (d+1)`, about `2 log₂ (m/τ) ≈ 18` bits more than on the schedule without slack, out of the
`0.4 k` bits of room between `2^(k+3)` and `2^(7 ⌊k/5⌋)`. Proved here, as object derivations for free
terms:

* `slack_guard_arith`: the arithmetic, from `52 + 4 (b₃ + b₄) + E ≤ q`, `k ≤ 5q + 4`,
  `B + 1 ≤ 2^b₄`: `m ≤ 2^20 q`, `(d+1)^2 ≤ 2^42 q^2 ≤ 2^(42+q)` and
  `(d+1)^2 (B+1) 2^(k+3) ≤ 2^(6q + b₄ + 49) ≤ 2^(7q)`;
* `slack_guard_of_room`: the truncation guard at the stage `t` of the slack schedule as soon as
  `52 + 4 (b₃ + b₄) + E ≤ ⌊k/5⌋` (the generalization of `ChartRecentringGuard.guard_of_room`; the
  room grows by the stage-independent `E` and keeps the constant `52`);
* `slack_truncation_on_schedule`: for the constant cap `c(x)` and the slack `taylorSlack`, the
  truncation guard at every stage `t < T` of the backward schedule ending at the demand `P`, from the
  single lower bound `5 (52 + 4 (b₃ + b₄) + E) ≤ P` (the generalization of
  `ChartRecentringGuard.truncation_on_schedule`). At an intermediate stage the room is paid by the
  demand `10 m'` of the stage `t+1`, whose half degree `m'` contains `E` and `256 τ' ≥ 4 (b₃ + b₄)`.

Not proved here: the displayed hypotheses (the room on `⌊k/5⌋` for `slack_guard_of_room`, the lower
bound on `P` for `slack_truncation_on_schedule`). Nothing else is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SlackScheduleGuard

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon horizon_final horizon_step)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open ActualScheduleClock (halfDegree demand demand_at degreeProgram degree_at degree_succ)
open ActualScheduleAssembly (onSchedule)
open WideCapOverlap (truncationGuard)
open ChartRecentringGuard (constantCap capAt constant_cap_at lengthSum subst_lengthSum)
open SlackScheduleProgram (taylorSlack slackOffset subst_slackOffset half_degree_closed)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open LeanProofs.IPRA.DiophantineNumberTheory.KhinchinReduced (sq_le_two_pow)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The arithmetic of the guard -/

private theorem mul_le_mul₂ {a b c d : PTm n} (h₁ : Γ ⊢[PRAAx] le a b) (h₂ : Γ ⊢[PRAAx] le c d) :
    Γ ⊢[PRAAx] le (a*c) (b*d) :=
  le_trans (mul_le_mul_right c h₁) (mul_le_mul_left b h₂)

private theorem two_pow_21 : Γ ⊢[PRAAx] pw two (num 21) ≐ (num 2097152 : PTm n) :=
  (congrAp2 powF (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] (two : PTm n) ≐ num 2)).eqTrans (pw_numeral 2 21)

/-- The guard from the room `52 + 4 (b₃ + b₄) + E ≤ q`, with `D = d+1 = 2m`, the closed form of
`m` on the slack schedule, `B+1 ≤ 2^b₄` and `k ≤ 5q + 4`. -/
theorem slack_guard_arith (k m q b3 b4 B D E : PTm n)
    (hD : Γ ⊢[PRAAx] D ≐ two*m)
    (hm : Γ ⊢[PRAAx] m ≐ num 131081*k+num 130816*b3+num 256*b4+num 785411+E)
    (hB : Γ ⊢[PRAAx] le (B+one) (pw two b4))
    (hk : Γ ⊢[PRAAx] le k (num 5*q+num 4))
    (hq : Γ ⊢[PRAAx] le (num 52+num 4*(b3+b4)+E) q) :
    Γ ⊢[PRAAx] le (D*(D*(B+one))*unit (succ (k+two))) (pw two (num 7*q)) := by
  have s1 : Γ ⊢[PRAAx] le D (num 2097152*q) := by
    ipra_le 262162*sl hk+786342*sl hq+38270314+2883736*𝔞 b3+3144856*𝔞 b4+786340*𝔞 E with -natEq hD-2*natEq hm
  have p21 := two_pow_21 (Γ := Γ) (n := n)
  have p42 : Γ ⊢[PRAAx] pw two (num 42) ≐ num 2097152*num 2097152 :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] (num 42 : PTm n) ≐ num 21+num 21) (.eqRefl two)).eqTrans
      ((pw_add two (num 21) (num 21)).eqTrans (congrMul p21 p21))
  have s2 : Γ ⊢[PRAAx] le (D*(D*(B+one))) (num 2097152*q*(num 2097152*q*pw two b4)) :=
    mul_le_mul₂ s1 (mul_le_mul₂ s1 hB)
  have s3 : Γ ⊢[PRAAx] num 2097152*q*(num 2097152*q*pw two b4) ≐ pw two (num 42)*(q*q)*pw two b4 := by
    ipra_lc -(𝔞 q*𝔞 q*𝔞 (pw two b4))*natEq p42
  have h4 : Γ ⊢[PRAAx] le (num 4) q := by ipra_le sl hq+48+4*𝔞 b3+4*𝔞 b4+𝔞 E
  have s5 : Γ ⊢[PRAAx] le (pw two (num 42)*(q*q)*pw two b4) (pw two (num 42)*pw two q*pw two b4) :=
    mul_le_mul_right _ (mul_le_mul_left _ (sq_le_two_pow h4))
  have s6 : Γ ⊢[PRAAx] pw two (num 42)*pw two q*pw two b4 ≐ pw two (num 42+q+b4) :=
    ((pw_add two (num 42+q) b4).eqTrans (congrMul (pw_add two (num 42) q) (.eqRefl _))).eqSymm
  have s7 : Γ ⊢[PRAAx] le (unit (succ (k+two))) (pw two (num 5*q+num 7)) :=
    pw_le_pw_exp Common.one_le_two (by ipra_le sl hk)
  have s8 : Γ ⊢[PRAAx] le (D*(D*(B+one))*unit (succ (k+two))) (pw two (num 42+q+b4)*pw two (num 5*q+num 7)) :=
    mul_le_mul₂ (le_trans s2 (le_congr s3.eqSymm s6 s5)) s7
  have s9 : Γ ⊢[PRAAx] pw two (num 42+q+b4)*pw two (num 5*q+num 7) ≐ pw two (num 42+q+b4+(num 5*q+num 7)) :=
    (pw_add two _ _).eqSymm
  have s10 : Γ ⊢[PRAAx] le (pw two (num 42+q+b4+(num 5*q+num 7))) (pw two (num 7*q)) :=
    pw_le_pw_exp Common.one_le_two (by ipra_le sl hq+3+4*𝔞 b3+3*𝔞 b4+𝔞 E)
  exact le_trans s8 (le_congr s9.eqSymm (.eqRefl _) s10)

/-! ### The guard at one stage -/

private theorem five_succ : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (num 4) := .eqRefl _

/-- The truncation guard at the stage `t` of the slack schedule, from the room
`52 + 4 (b₃ + b₄) + E ≤ ⌊k/5⌋` with `B = cap(t,x)` and `E = 16 c + ℓ(x)`. -/
theorem slack_guard_of_room (cap : PTm 2) (g : Grid) (ℓ : PTm 1) (t k x : PTm n)
    (room : Γ ⊢[PRAAx] le (num 52+num 4*lengthSum (inst2 cap t x)+slackOffset g ℓ x) (quo k (num 5))) :
    Γ ⊢[PRAAx] truncationGuard (inst3 degreeProgram t (ap3 (demand cap (taylorSlack cap g ℓ)) t k x) x)
      (inst3 degreeProgram (succ t) k x) (inst2 cap t x) k := by
  let B := inst2 cap t x
  let q := quo k (num 5)
  have hD := degree_succ (Γ := Γ) cap (taylorSlack cap g ℓ) t k x
  have hm := half_degree_closed (Γ := Γ) cap g ℓ t k x
  have hB : Γ ⊢[PRAAx] le (B+one) (pw two (binaryLength (two*(two*(B+one))))) :=
    le_trans (by ipra_le 3*𝔞 (B+one)) (binary_length_correct (two*(two*(B+one)))).andE₁
  have hk : Γ ⊢[PRAAx] le k (num 5*q+num 4) := by
    have h := Division.lt_mul_succ_quo (Γ := Γ) (x := k) five_succ
    ipra_le sl h
  have hq : Γ ⊢[PRAAx] le (num 52+num 4*(binaryLength (num 3*(B+one))+binaryLength (two*(two*(B+one))))+
      slackOffset g ℓ x) q := room
  have core := slack_guard_arith k _ q _ _ B _ _ hD hm hB hk hq
  have h1 : Γ ⊢[PRAAx] le one q := le_trans (by ipra_le 51+4*𝔞 (lengthSum B)+𝔞 (slackOffset g ℓ x)) room
  have split : Γ ⊢[PRAAx] q ≐ succ (monus q one) := (eq_add_of_le h1).eqTrans (by ipra_ring)
  have back : Γ ⊢[PRAAx] succ (pred q) ≐ q :=
    (congrSucc ((congrPred split).eqTrans (pred_succ _))).eqTrans split.eqSymm
  unfold truncationGuard
  rw [degree_at (succ t) k x]
  exact le_congr (.eqRefl _) (congrAp2 powF (congrMul (.eqRefl _) back.eqSymm) (.eqRefl two)) core

/-! ### The guard on the schedule -/

/-- At an intermediate stage the room is paid by the demand of the next stage. -/
theorem slack_intermediate_room (c : PTm 1) (g : Grid) (ℓ : PTm 1) (t k x : PTm n) :
    Γ ⊢[PRAAx] le (num 52+num 4*lengthSum (capAt c x)+slackOffset g ℓ x)
      (quo (ap3 (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (succ t) k x) (num 5)) := by
  let B := capAt c x
  have hm := half_degree_closed (Γ := Γ) (constantCap c) g ℓ (succ t) k x
  rw [constant_cap_at] at hm
  have hp := demand_at (Γ := Γ) (constantCap c) (taylorSlack (constantCap c) g ℓ) (succ t) k x
  have hq : Γ ⊢[PRAAx] quo (ap3 (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (succ t) k x) (num 5) ≐
      num 2*halfDegree (constantCap c) (taylorSlack (constantCap c) g ℓ) (succ t) k x :=
    Division.quo_eq_mul five_succ (hp.eqTrans (by ipra_ring))
  refine le_congr (.eqRefl _) hq.eqSymm ?_
  unfold lengthSum
  ipra_le 262162*𝔞 k+261628*𝔞 (binaryLength (num 3*(B+one)))+508*𝔞 (binaryLength (two*(two*(B+one))))+
    1570770+𝔞 (slackOffset g ℓ x) with 2*natEq hm

private theorem horizon_index (D : PR 3) (T P X : PTm n) {s s' : PTm n} (h : Γ ⊢[PRAAx] s ≐ s') :
    Γ ⊢[PRAAx] horizon D T P s X ≐ horizon D T P s' X := by
  ipra_congr (horizon D (var 1) (var 2) (var 0) (var 3) : PTm 4) with [h, .eqRefl T, .eqRefl P, .eqRefl X]

/-- The room at every stage `t < T`, from the lower bound on the final demand. -/
theorem slack_stage_room (c : PTm 1) (g : Grid) (ℓ : PTm 1) (T P x t : PTm n) (ht : Γ ⊢[PRAAx] lt t T)
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset g ℓ x)) P) :
    Γ ⊢[PRAAx] le (num 52+num 4*lengthSum (capAt c x)+slackOffset g ℓ x)
      (quo (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) T P (succ t) x) (num 5)) := by
  let D := demand (constantCap c) (taylorSlack (constantCap c) g ℓ)
  refine .orE (lt_or_le (succ t) T) ?_ ?_
  · have step : (lt (succ t) T :: Γ) ⊢[PRAAx] horizon D T P (succ t) x ≐
        ap3 D (succ t) (horizon D T P (succ (succ t)) x) x := horizon_step D T P (succ t) x Prf.hyp0
    exact le_congr (.eqRefl _) (congrAp2 quoF step.eqSymm (.eqRefl _))
      (slack_intermediate_room c g ℓ t (horizon D T P (succ (succ t)) x) x)
  · have last : (le T (succ t) :: Γ) ⊢[PRAAx] succ t ≐ T := le_antisymm ht.wk Prf.hyp0
    have read : (le T (succ t) :: Γ) ⊢[PRAAx] horizon D T P (succ t) x ≐ P :=
      (horizon_index D T P x last).eqTrans (horizon_final D T P x)
    exact le_congr (.eqRefl _) (congrAp2 quoF read.eqSymm (.eqRefl _))
      (Division.le_quo_of_mul_le five_succ final.wk)

/-- The truncation guard at every stage of the backward schedule with the constant cap `c(x)` and
the Taylor slack, from the lower bound `5 (52 + 4 (b₃ + b₄) + 16 c + ℓ(x)) ≤ P` on the final
demand. -/
theorem slack_truncation_on_schedule (c : PTm 1) (g : Grid) (ℓ : PTm 1) (T P x : PTm n)
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset g ℓ x)) P) :
    Γ ⊢[PRAAx] onSchedule T
      (truncationGuard
        (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (var 0)
          (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P)
            (succ (var 0)) (Syn.shift x))
            (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0))
          (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P)
            (succ (var 0)) (Syn.shift x))
          (Syn.shift x))
        (inst2 (constantCap c) (var 0) (Syn.shift x))
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P)
          (succ (var 0)) (Syn.shift x))) := by
  refine .allI (.impI ?_)
  have fs : (Γ.map Fm.shift) ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c (Syn.shift x))+
      slackOffset g ℓ (Syn.shift x))) (Syn.shift P) := by
    simpa [Fm.shift,Syn.shift,subst_lengthSum,subst_slackOffset] using final.shift
  have room := slack_stage_room c g ℓ (Syn.shift T) (Syn.shift P) (Syn.shift x) (var 0) Prf.hyp0 fs.wk
  exact slack_guard_of_room (constantCap c) g ℓ (var 0)
    (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0))
      (Syn.shift x)) (Syn.shift x)
    (by rw [constant_cap_at]; exact room)

#print axioms slack_guard_of_room
#print axioms slack_truncation_on_schedule

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SlackScheduleGuard
