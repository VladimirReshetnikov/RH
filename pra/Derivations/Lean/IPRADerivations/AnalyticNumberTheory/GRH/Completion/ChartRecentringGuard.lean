import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideCapOverlap
import IPRADerivations.DiophantineNumberTheory.KhinchinReduced

/-!
# The truncation guard on a schedule whose cap does not depend on the stage

Notation as in `ActualScheduleClock` and `WideCapOverlap`. The truncation guard
`WideCapOverlap.truncationGuard d d' B k` is `(d+1)^2 (B+1) 2^(k+3) ≤ 2^(7(d'+1))`, where at the
stage `t` with the demand `k` of the stage `t+1`: `B = cap(t,x)`, `d+1 = 2m` with
`m = 4 τ + k + extra(t,k,x)`, `τ = stepTail B (k+2)`, and `d'+1 = ⌊k/5⌋`.

The step tail is an explicit linear function (`tail_closed`): with `b₃ = binaryLength (3(B+1))` and
`b₄ = binaryLength (4(B+1))` (`lengthSum B = b₃ + b₄`),

  `stepTail B (k+2) = 512 k + 511 b₃ + b₄ + 3068`,

because the clock of the two-radius chain doubles its precision and adds `b₃ + 4` at each of its
eight steps (`clock_eight`). Proved here, as object derivations for free terms:

* `guard_of_room`: on the schedule without slack (`extra = 0`, `noSlack`), the truncation guard at the
  stage `t` holds as soon as `52 + 4 (b₃ + b₄) ≤ ⌊k/5⌋`. The arithmetic: `m ≤ 2^14 ⌊k/5⌋`,
  `⌊k/5⌋^2 ≤ 2^⌊k/5⌋`, `B+1 ≤ 2^b₄` and `k ≤ 5⌊k/5⌋ + 4` give
  `(d+1)^2 (B+1) 2^(k+3) ≤ 2^(6⌊k/5⌋ + b₄ + 37) ≤ 2^(7⌊k/5⌋)`;
* `truncation_on_schedule`: for the cap program `constantCap c` (`cap(t,x) = c(x)`, constant in the
  stage) and no slack, the truncation guard at every stage `t < T` of the backward schedule ending at
  the demand `P`, from the single lower bound `5 (52 + 4 (b₃ + b₄)) ≤ P` on the final demand
  (`b₃`, `b₄` computed from `B = c(x)`). At an intermediate stage the demand of the stage `t+1` is
  `k = 10 m'` with `m' ≥ 4 τ' ≥ 4 (511 b₃ + b₄ + 3068)`, which pays for the room with the same `B`
  because the cap does not move; at the stage `T-1` the demand is `P` itself.

Not proved here: the displayed hypotheses (the room on `⌊k/5⌋` for `guard_of_room`, the lower bound
on `P` for `truncation_on_schedule`). Nothing else is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartRecentringGuard

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon horizon_final horizon_step)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open ActualLaplaceStep (stepClock stepTail)
open ActualScheduleClock (tail halfDegree demand demand_at degreeProgram degree_at degree_succ)
open ActualScheduleAssembly (onSchedule)
open PrimeRemainderTwoRadiusChain (clock clock_zero clock_succ)
open PrimeRemainderTwoRadiusPropagation (inputPrecision splitDegree)
open PrimeRemainderTwoRadiusOverlap (stepPrecision)
open WideCapOverlap (truncationGuard)
open LeanProofs.IPRA.DiophantineNumberTheory.KhinchinReduced (sq_le_two_pow)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The programs -/

/-- The cap program `cap(t,x) = c(x)`: it does not read the stage. -/
def constantCap (c : PTm 1) : PTm 2 := Syn.subst ![var 1] c

/-- The value `c(x)` of the constant cap. -/
def capAt (c : PTm 1) (x : PTm n) : PTm n := Syn.subst ![x] c

@[simp] theorem subst_capAt {m : ℕ} (σ : Fin n → PTm m) (c : PTm 1) (x : PTm n) :
    Syn.subst σ (capAt c x) = capAt c (Syn.subst σ x) := by
  simp only [capAt,Syn.subst_subst]; congr 1; funext i; fin_cases i; simp

theorem constant_cap_at (c : PTm 1) (t x : PTm n) : inst2 (constantCap c) t x = capAt c x := by
  simp only [constantCap,capAt,inst2,Syn.subst_subst]; congr 1; funext i; fin_cases i; simp

/-- The schedule without slack: `extra = 0`. -/
def noSlack : PTm 3 := zero

theorem no_slack_at (t k x : PTm n) : inst3 noSlack t k x = zero := by
  simp [noSlack,inst3]

/-- `b₃ + b₄ = binaryLength (3(B+1)) + binaryLength (4(B+1))`. -/
def lengthSum (B : PTm n) : PTm n := binaryLength (num 3*(B+one))+binaryLength (two*(two*(B+one)))
ipra_subst lengthSum [subst_binaryLength]

/-! ### The step tail in closed form -/

theorem step_precision_closed (M c : PTm n) :
    Γ ⊢[PRAAx] stepPrecision M c ≐ two*c+binaryLength M+num 4 := by
  unfold stepPrecision inputPrecision splitDegree
  ipra_ring

private theorem clock_step {M k j c c' : PTm n} (h : Γ ⊢[PRAAx] clock M k j ≐ c)
    (e : Γ ⊢[PRAAx] two*c+binaryLength M+num 4 ≐ c') : Γ ⊢[PRAAx] clock M k (succ j) ≐ c' :=
  (clock_succ M k _).eqTrans ((step_precision_closed M _).eqTrans
    ((congrAdd (congrAdd (congrMul (.eqRefl two) h) (.eqRefl _)) (.eqRefl _)).eqTrans e))

/-- Eight doublings: `clock M k 8 = 256 k + 255 (binaryLength M + 4)`. -/
theorem clock_eight (M k : PTm n) :
    Γ ⊢[PRAAx] clock M k (num 8) ≐ num 256*k+num 255*binaryLength M+num 1020 := by
  let b := binaryLength M
  have c1 : Γ ⊢[PRAAx] clock M k (num 1) ≐ two*k+b+num 4 := clock_step (clock_zero M k) (.eqRefl _)
  have c2 : Γ ⊢[PRAAx] clock M k (num 2) ≐ num 4*k+num 3*b+num 12 := clock_step c1 (by ipra_ring)
  have c3 : Γ ⊢[PRAAx] clock M k (num 3) ≐ num 8*k+num 7*b+num 28 := clock_step c2 (by ipra_ring)
  have c4 : Γ ⊢[PRAAx] clock M k (num 4) ≐ num 16*k+num 15*b+num 60 := clock_step c3 (by ipra_ring)
  have c5 : Γ ⊢[PRAAx] clock M k (num 5) ≐ num 32*k+num 31*b+num 124 := clock_step c4 (by ipra_ring)
  have c6 : Γ ⊢[PRAAx] clock M k (num 6) ≐ num 64*k+num 63*b+num 252 := clock_step c5 (by ipra_ring)
  have c7 : Γ ⊢[PRAAx] clock M k (num 7) ≐ num 128*k+num 127*b+num 508 := clock_step c6 (by ipra_ring)
  exact clock_step c7 (by ipra_ring)

/-- `stepTail B (k+2) = 512 k + 511 b₃ + b₄ + 3068`. -/
theorem tail_closed (B k : PTm n) :
    Γ ⊢[PRAAx] stepTail B (k+two) ≐
      num 512*k+num 511*binaryLength (num 3*(B+one))+binaryLength (two*(two*(B+one)))+num 3068 := by
  have c := clock_eight (Γ := Γ) (num 3*(B+one)) (k+two)
  unfold stepTail stepClock inputPrecision splitDegree
  ipra_lc 2*natEq c

/-! ### The arithmetic of the guard -/

/-- The guard from the room `52 + 4 (b₃ + b₄) ≤ q`, with `D = d+1 = 2m`, the closed form of `m`,
`B+1 ≤ 2^b₄` and `k ≤ 5q + 4`. -/
theorem guard_arith (k m q b3 b4 B D : PTm n)
    (hD : Γ ⊢[PRAAx] D ≐ two*m)
    (hm : Γ ⊢[PRAAx] m ≐ num 2049*k+num 2044*b3+num 4*b4+num 12272)
    (hB : Γ ⊢[PRAAx] le (B+one) (pw two b4))
    (hk : Γ ⊢[PRAAx] le k (num 5*q+num 4))
    (hq : Γ ⊢[PRAAx] le (num 52+num 4*(b3+b4)) q) :
    Γ ⊢[PRAAx] le (D*(D*(B+one))*unit (succ (k+two))) (pw two (num 7*q)) := by
  have p15 : Γ ⊢[PRAAx] pw two (num 15) ≐ num 32768 :=
    (by ipra_pow_eq : Γ ⊢[PRAAx] pw two (num 15) ≐ num 1024*num 32).eqTrans (by ipra_ring)
  have s1 : Γ ⊢[PRAAx] le D (pw two (num 15)*q) := by ipra_rw [p15]; ipra_le! with [hD, hm, hk, hq]
  have s2 : Γ ⊢[PRAAx] le (D*(D*(B+one))) (pw two (num 15)*q*(pw two (num 15)*q*pw two b4)) :=
    le_trans (mul_le_mul_right _ s1) (mul_le_mul_left _ (le_trans (mul_le_mul_right _ s1) (mul_le_mul_left _ hB)))
  have s5 := sq_le_two_pow (by ipra_le! with [hq] : Γ ⊢[PRAAx] le (num 4) q)
  have s8 : Γ ⊢[PRAAx] le (D*(D*(B+one))) (pw two (num 30)*pw two q*pw two b4) :=
    le_trans (le_congr (.eqRefl _) (by ipra_pow_eq : Γ ⊢[PRAAx]
      pw two (num 15)*q*(pw two (num 15)*q*pw two b4) ≐ pw two (num 30)*(q*q)*pw two b4) s2)
      (mul_le_mul_right _ (mul_le_mul_left _ s5))
  have hk' : Γ ⊢[PRAAx] le (succ (k+two)) (num 5*q+num 7) := by ipra_le! with [hk]
  have s9 : Γ ⊢[PRAAx] le (unit (succ (k+two))) (pw two (num 5*q+num 7)) := by
    unfold unit; ipra_pow_le with [hk']
  have hexp : Γ ⊢[PRAAx] le (num 30+q+b4+(num 5*q+num 7)) (num 7*q) := by ipra_le! with [hq]
  exact le_trans (le_trans (mul_le_mul_right _ s8) (mul_le_mul_left _ s9)) (by ipra_pow_le with [hexp])

/-! ### The guard at one stage -/

/-- `m = 4 τ + k = 2049 k + 2044 b₃ + 4 b₄ + 12272` on the schedule without slack. -/
theorem half_degree_closed (cap : PTm 2) (t k x : PTm n) :
    Γ ⊢[PRAAx] halfDegree cap noSlack t k x ≐
      num 2049*k+num 2044*binaryLength (num 3*(inst2 cap t x+one))+
        num 4*binaryLength (two*(two*(inst2 cap t x+one)))+num 12272 := by
  have c := tail_closed (Γ := Γ) (inst2 cap t x) k
  unfold halfDegree tail
  rw [no_slack_at]
  ipra_lc 4*natEq c

theorem guard_of_room (cap : PTm 2) (t k x : PTm n)
    (room : Γ ⊢[PRAAx] le (num 52+num 4*lengthSum (inst2 cap t x)) (quo k (num 5))) :
    Γ ⊢[PRAAx] truncationGuard (inst3 degreeProgram t (ap3 (demand cap noSlack) t k x) x)
      (inst3 degreeProgram (succ t) k x) (inst2 cap t x) k := by
  let B := inst2 cap t x
  let q := quo k (num 5)
  have hB : Γ ⊢[PRAAx] le (B+one) (pw two (binaryLength (two*(two*(B+one))))) :=
    le_trans (by ipra_le!) (binary_length_correct (two*(two*(B+one)))).andE₁
  have hk : Γ ⊢[PRAAx] le k (num 5*q+num 4) := by
    have h := Division.lt_mul_succ_quo (Γ := Γ) (x := k) (.eqRefl _ : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (num 4))
    ipra_le! with [h]
  have core := guard_arith k _ q _ _ B _ (degree_succ cap noSlack t k x) (half_degree_closed cap t k x) hB hk room
  unfold truncationGuard; rw [degree_at (succ t) k x]
  ipra_rw [← Common.pos_of_one_le (by ipra_le! with [room] : Γ ⊢[PRAAx] le one q)]
  exact core

/-! ### The guard on the schedule -/

/-- At an intermediate stage the room is paid by the demand of the next stage. -/
theorem intermediate_room (c : PTm 1) (t k x : PTm n) :
    Γ ⊢[PRAAx] le (num 52+num 4*lengthSum (capAt c x))
      (quo (ap3 (demand (constantCap c) noSlack) (succ t) k x) (num 5)) := by
  have hm := half_degree_closed (Γ := Γ) (constantCap c) (succ t) k x
  rw [constant_cap_at] at hm
  have hq : Γ ⊢[PRAAx] quo (ap3 (demand (constantCap c) noSlack) (succ t) k x) (num 5) ≐
      num 2*halfDegree (constantCap c) noSlack (succ t) k x :=
    Division.quo_eq_mul (.eqRefl _ : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (num 4))
      ((demand_at (constantCap c) noSlack (succ t) k x).eqTrans (by ipra_ring))
  ipra_rw [hq]; unfold lengthSum; ipra_le! with [hm]

/-- The room at every stage `t < T`, from the lower bound on the final demand. -/
theorem stage_room (c : PTm 1) (T P x t : PTm n) (ht : Γ ⊢[PRAAx] lt t T)
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x))) P) :
    Γ ⊢[PRAAx] le (num 52+num 4*lengthSum (capAt c x))
      (quo (horizon (demand (constantCap c) noSlack) T P (succ t) x) (num 5)) := by
  let D := demand (constantCap c) noSlack
  refine .orE (lt_or_le (succ t) T) ?_ ?_
  · ipra_rw [horizon_step D T P (succ t) x Prf.hyp0]
    exact intermediate_room c t (horizon D T P (succ (succ t)) x) x
  · have last : (le T (succ t) :: Γ) ⊢[PRAAx] succ t ≐ T := le_antisymm ht.wk Prf.hyp0
    have read : (le T (succ t) :: Γ) ⊢[PRAAx] horizon D T P (succ t) x ≐ P := by
      have hcongr : (le T (succ t) :: Γ) ⊢[PRAAx] horizon D T P (succ t) x ≐ horizon D T P T x := by
        ipra_congr (horizon D (var 1) (var 2) (var 0) (var 3) : PTm 4) with [last, .eqRefl T, .eqRefl P, .eqRefl x]
      exact hcongr.eqTrans (horizon_final D T P x)
    ipra_rw [read]
    exact Division.le_quo_of_mul_le (.eqRefl _ : _ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (num 4)) final.wk

/-- The truncation guard at every stage of the backward schedule with the constant cap `c(x)` and no
slack, from the lower bound `5 (52 + 4 (b₃ + b₄)) ≤ P` on the final demand. -/
theorem truncation_on_schedule (c : PTm 1) (T P x : PTm n)
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x))) P) :
    Γ ⊢[PRAAx] onSchedule T
      (truncationGuard
        (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) noSlack) (var 0)
          (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
            (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0))
          (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
          (Syn.shift x))
        (inst2 (constantCap c) (var 0) (Syn.shift x))
        (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))) := by
  unfold onSchedule
  ipra_enter [ht] with [final] using [subst_lengthSum]
  have room := stage_room c (Syn.shift T) (Syn.shift P) (Syn.shift x) (var 0) ht final
  exact guard_of_room (constantCap c) (var 0)
    (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
    (Syn.shift x) (by rw [constant_cap_at]; exact room)

#print axioms tail_closed
#print axioms guard_of_room
#print axioms truncation_on_schedule

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartRecentringGuard
