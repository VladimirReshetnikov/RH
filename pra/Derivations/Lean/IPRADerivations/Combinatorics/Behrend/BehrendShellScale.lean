import IPRADerivations.Core.InductionTactic
import IPRADerivations.Core.SubstCommand
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Combinatorics.Behrend.BehrendDigitShell
import IPRADerivations.Core.Search
import IPRADerivations.Foundations.DyadicGain
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.PowerTactics

/-! # Choosing a Behrend shell by bounded search

Given `W ≤ P ≤ W^N` and `(2ℓ)^N ≤ W` with positive `ℓ` and `N`, select
the largest `H` such that `H^N W ≤ P`. The shell of size `C` in the
resulting digit box satisfies `(2ℓ H)^N ≤ P` and `3ℓ P ≤ W^4 C`. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Combinatorics.BehrendShellScale

open_ipra
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_reserve)
open BehrendDigitShell (boxClass shellCount shellRadius shell_cardinality)
open LeanProofs.IPRA.Foundations.FiniteLargestFiber (count_le_size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def overflow : PTm 2 :=
  monus (succ (fstT (var 1))) (pw (var 0) (fstT (sndT (var 1)))*sndT (sndT (var 1)))

private def parameters (P N W : PTm n) : PTm n := pairT P (pairT N W)

private def firstOutside (P N W : PTm n) : PTm n := Search.mu overflow (succ (succ W)) (parameters P N W)

/-- The largest side for which `H^N * W` fits the field-size bound. -/
def side (P N W : PTm n) : PTm n := pred (firstOutside P N W)

ipra_subst side [firstOutside, parameters, Search.mu, subst_ap2, subst_pairT]

private theorem overflow_at (P N W i : PTm n) :
    Γ ⊢[PRAAx] inst2 overflow i (parameters P N W) ≐ monus (succ P) (pw i N*W) := by
  ipra_eval [overflow, parameters, pw, subst_ap2]

/-- The side is positive, fits the bound and cannot be increased. -/
theorem side_bounds (P N W : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hN : Γ ⊢[PRAAx] le one N)
    (lo : Γ ⊢[PRAAx] le W P) (hi : Γ ⊢[PRAAx] le P (pw W N)) :
    let H := side P N W
    Γ ⊢[PRAAx] le one H ⋏ le H W ⋏ le (pw H N*W) P ⋏ lt P (pw (succ H) N*W) := by
  intro H
  let e := firstOutside P N W
  let cap := succ (succ W)
  have before : Γ ⊢[PRAAx] lt P (pw (succ W) N*W) := by
    have strict := PowerTactics.pt_pw_lt_pw_succ (a := W) (le_refl (succ W)) hN
    ipra_le! with [hi, strict, hW]
  have found := Search.search_found (N := cap) ((overflow_at P N W (succ W)).eqTrans before) (le_refl cap)
  have past : Γ ⊢[PRAAx] lt P (pw e N*W) := (overflow_at P N W e).eqSymm.eqTrans found.andE₂.andE₁
  have eTwo : Γ ⊢[PRAAx] le two e := by
    ipra_rcases lt_or_le one e as h | h with [lo, past]
    · exact h
    · have hp := le_congr (.eqRefl _) (pw_base_one N) (pw_le_pw N h)
      exact le_lt_absurd _ (le_trans (by ipra_le 𝔞 W * sl hp) lo) past
  have eRead : Γ ⊢[PRAAx] e ≐ succ H := Common.pos_of_one_le (le_trans Common.one_le_two eTwo)
  have H₁ : Γ ⊢[PRAAx] le one H := by ipra_le! with [eTwo, eRead]
  have foundBound : Γ ⊢[PRAAx] le e (succ W) := found.andE₂.andE₂
  have H₂ : Γ ⊢[PRAAx] le H W := by ipra_le! with [foundBound, eRead]
  have earlier : Γ ⊢[PRAAx] lt H e := le_congr eRead (.eqRefl _) (le_refl e)
  have absent := Search.search_minimal (f := overflow) (N := cap) (x := parameters P N W) earlier
  have fit : Γ ⊢[PRAAx] le (pw H N*W) P := by
    ipra_rcases lt_or_le P (pw H N*W) as h | h with [absent]
    · exact .botE _ (absent.impE ((overflow_at P N W H).eqTrans h))
    · exact h
  have top : Γ ⊢[PRAAx] lt P (pw (succ H) N*W) := by
    ipra_rw [← eRead]
    exact past
  exact .andI H₁ (.andI H₂ (.andI fit top))

/-- The whole box fits after scaling by `W`, hence so does its chosen shell.
This upper bound needs no restriction on the radix. -/
theorem selected_shell_upper (P N W : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hN : Γ ⊢[PRAAx] le one N)
    (lo : Γ ⊢[PRAAx] le W P) (hi : Γ ⊢[PRAAx] le P (pw W N)) :
    Γ ⊢[PRAAx] le (shellCount N (side P N W)*W) P := by
  let H := side P N W
  have count : Γ ⊢[PRAAx] le (shellCount N H) (pw H N) :=
    count_le_size boxClass (pw H N) (pairT N H) (shellRadius N H)
  exact le_trans (mul_le_mul_right W count) (side_bounds P N W hW hN lo hi).andE₂.andE₂.andE₁

/-- The radix condition pays the full counting factor. -/
theorem shell_count_room (N W l : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hl : Γ ⊢[PRAAx] le one l)
    (room : Γ ⊢[PRAAx] le (pw (two*l) N) W) :
    Γ ⊢[PRAAx] le (num 3*l*N*pw two N) (pw W (num 3)) := by
  let B := two*l
  let e := pred N
  have bTwo : Γ ⊢[PRAAx] le two B := by ipra_le! with [hl] using [B]
  have nRead := Common.pos_of_one_le hN
  have nPower : Γ ⊢[PRAAx] le N (pw B e) :=
    le_trans (le_congr nRead.eqSymm (.eqRefl _) (amplitude_reserve e)) (pw_le_pw e bTwo)
  have bpw : Γ ⊢[PRAAx] B*pw B e ≐ pw B N := by
    ipra_rw [nRead]
    ipra_pow_eq
  have bWidth : Γ ⊢[PRAAx] le (B*N) W :=
    le_trans (le_congr (.eqRefl _) bpw (mul_le_mul_left B nPower)) room
  have bBinary := le_trans (pw_le_pw N bTwo) room
  have hTwo : Γ ⊢[PRAAx] le two W := le_trans (le_base_pw hN) bBinary
  have step : Γ ⊢[PRAAx] le (num 3*l*N*pw two N) (two*((B*N)*pw two N)) := by
    ipra_le! with [hN, hl, zero_le (pw two N)] using [B]
  have cube : Γ ⊢[PRAAx] W*(W*W) ≐ pw W (num 3) := by ipra_pow_eq
  ipra_le! with [step, cube, Common.mul_le_mul hTwo (Common.mul_le_mul bWidth bBinary)]

private def reserve (t : PTm n) : Fm PTm n :=
  le ((t*t+num 4*t+num 16)*pw (num 3) t) (num 16*(pw two t*pw two t))

private theorem reserve_step (t : PTm n) (ih : Γ ⊢[PRAAx] reserve t) :
    Γ ⊢[PRAAx] reserve (succ t) := by
  unfold reserve at ih ⊢
  ipra_rw [pw_succ (num 3) t, pw_succ two t]
  ipra_rcases le_total t one as h | h with [ih] <;>
    ipra_le 4*sl ih + 𝔞 (pw (num 3) t)*sl h*sl h

/-- `3N·3^N ≤ 4·4^N`. For `Q(t) = t² + 4t + 16` the induction step
uses `4Q(t) − 3Q(t+1) = (t−1)²`. Then `Q(N) − 12N = (N−4)²`. -/
theorem three_four_gain (N : PTm n) :
    Γ ⊢[PRAAx] le (num 3*N*pw (num 3) N) (num 4*(pw two N*pw two N)) := by
  have bound : Γ ⊢[PRAAx] reserve N := by
    ipra_qfind_at N with (reserve (var 0)) (le_QF _ _) [reserve, le, pw, subst_ap2]
    · change Γ ⊢[PRAAx] reserve zero
      unfold reserve
      ipra_rw [pw_zero (num 3), pw_zero two]
      ipra_le 0
    · exact reserve_step (var 0) Prf.hyp0
  unfold reserve at bound
  apply Common.mul_cancel_le (OrderTactics.one_le_num (k := 4) (by decide))
  ipra_rcases le_total N (num 4) as h | h with [bound] <;>
    ipra_le sl bound + 𝔞 (pw (num 3) N)*sl h*sl h

/-- Above side one, replacing `H` by `H+1` costs at most `3/2` per digit. -/
theorem adjacent_power (N H : PTm n) (hH : Γ ⊢[PRAAx] le two H) :
    Γ ⊢[PRAAx] le (num 3*N*pw (succ H) N) (num 4*pw two N*pw H N) := by
  have step : Γ ⊢[PRAAx] le (two*succ H) (num 3*H) := by ipra_le sl hH
  have powers := le_congr (pw_mul_bases two (succ H) N) (pw_mul_bases (num 3) H N) (pw_le_pw N step)
  have gain := three_four_gain (Γ := Γ) N
  apply Common.mul_cancel_le (pw_one_le Common.one_le_two N)
  ipra_le 3*𝔞 N*sl powers + 𝔞 (pw H N)*sl gain

private theorem shell_growth (N W l H : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hl : Γ ⊢[PRAAx] le one l) (hH : Γ ⊢[PRAAx] le one H)
    (room : Γ ⊢[PRAAx] le (pw (two*l) N) W) (width : Γ ⊢[PRAAx] le (two*l*H) W) :
    Γ ⊢[PRAAx] le (num 3*l*N*pw (succ H) N*(H*H)) (W*W*W*pw H N) := by
  ipra_rcases lt_or_le one H as h | h with [hN, hl, hH, room, width]
  · have hb := le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left two hl)
    have span := le_trans (mul_le_mul_right H hb) width
    have scale := Common.mul_le_mul (Common.mul_le_mul width span) (le_trans (pw_le_pw N hb) room)
    have gain := adjacent_power N H h
    ipra_le 𝔞 l*𝔞 H*𝔞 H*sl gain + 𝔞 (pw H N)*sl scale
  · ipra_rw [le_antisymm h hH, pw_base_one N] using [pw]
    exact le_congr (by ipra_ring) (by ipra_pow_eq) (shell_count_room N W l hN hl room)

/-- The selected shell fits the radix and satisfies a fourth-power count bound. -/
theorem selected_shell_budget_fourth (P N W l : PTm n)
    (hN : Γ ⊢[PRAAx] le one N)
    (lo : Γ ⊢[PRAAx] le W P) (hi : Γ ⊢[PRAAx] le P (pw W N))
    (hl : Γ ⊢[PRAAx] le one l) (radixRoom : Γ ⊢[PRAAx] le (pw (two*l) N) W) :
    let H := side P N W
    let B := two*l*H
    let C := shellCount N H
    Γ ⊢[PRAAx] le one H ⋏ le (pw B N) P ⋏ le (num 3*l*P) (pw W (num 4)*C) := by
  intro H B C
  have hW := le_trans (pw_one_le (Common.one_le_two_mul l hl) N) radixRoom
  have bounds := side_bounds P N W hW hN lo hi
  have hH := bounds.andE₁
  have fit : Γ ⊢[PRAAx] le (pw B N) P := le_trans
    (le_congr (pw_mul_bases (two*l) H N).eqSymm (mul_comm _ _) (mul_le_mul_right (pw H N) radixRoom))
    bounds.andE₂.andE₂.andE₁
  have width := PowerTactics.pt_le_of_pw_le_pw hN (le_trans fit hi)
  have growth := shell_growth N W l H hN hl hH radixRoom width
  have shell : Γ ⊢[PRAAx] le (pw H N) (N*(H*H)*C) := (shell_cardinality N H hN hH).andE₂
  have pay : Γ ⊢[PRAAx] le (num 3*l*pw (succ H) N) (W*W*W*C) := by
    apply Common.mul_cancel_le (Common.one_le_mul _ _ hN (Common.one_le_mul _ _ hH hH))
    exact le_trans (le_congr (by ipra_ring) (.eqRefl _) growth)
      (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (W*W*W) shell))
  have upper := mul_le_mul_left (num 3*l) (le_of_lt bounds.andE₂.andE₂.andE₂)
  exact .andI hH (.andI fit (le_trans upper
    (le_congr (mul_assoc _ _ _) (by ipra_pow_eq) (mul_le_mul_right W pay))))

/-- The sixth-power estimate used in the place-list construction. -/
theorem selected_shell_budget (P N W l : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hN : Γ ⊢[PRAAx] le one N)
    (lo : Γ ⊢[PRAAx] le W P) (hi : Γ ⊢[PRAAx] le P (pw W N))
    (hl : Γ ⊢[PRAAx] le one l) (radixRoom : Γ ⊢[PRAAx] le (pw (two*l) N) W) :
    let H := side P N W
    let B := two*l*H
    let C := shellCount N H
    Γ ⊢[PRAAx] le one H ⋏ le (pw B N) P ⋏ le (num 3*l*P) (pw W (num 6)*C) := by
  intro H B C
  have h := selected_shell_budget_fourth P N W l hN lo hi hl radixRoom
  have grow : Γ ⊢[PRAAx] le (num 4) (num 6) := by ipra_le 2
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (le_trans h.andE₂.andE₂
    (mul_le_mul_right C (pw_le_pw_exp hW grow))))

end LeanProofs.IPRA.Combinatorics.BehrendShellScale

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendShellScale
export LeanProofs.IPRA.Combinatorics.BehrendShellScale
  (side subst_side side_bounds selected_shell_upper shell_count_room
    three_four_gain adjacent_power selected_shell_budget_fourth
    selected_shell_budget)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendShellScale
