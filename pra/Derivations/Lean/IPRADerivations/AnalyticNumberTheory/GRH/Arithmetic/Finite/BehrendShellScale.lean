import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendDigitShell
import IPRADerivations.Core.Search
import IPRADerivations.Foundations.DyadicGain

/-! Choose the digit box from the original scale and field size.
The largest permitted integer side gives the same sixth-power count. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendShellScale

open_ipra
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_reserve)
open BehrendDigitShell (shellCount shell_cardinality)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def overflow : PTm 2 :=
  monus (succ (fstT (var 1))) (pw (var 0) (fstT (sndT (var 1)))*sndT (sndT (var 1)))

private def parameters (P N W : PTm n) : PTm n := pairT P (pairT N W)

private def firstOutside (P N W : PTm n) : PTm n := Search.mu overflow (succ (succ W)) (parameters P N W)

/-- The largest side for which `H^N * W` fits the field-size bound. -/
def side (P N W : PTm n) : PTm n := pred (firstOutside P N W)

private theorem overflow_at (P N W i : PTm n) :
    Γ ⊢[PRAAx] inst2 overflow i (parameters P N W) ≐ monus (succ P) (pw i N*W) := by
  simp only [overflow, inst2, PTm.subst_monus, PTm.subst_mul, PTm.subst_succ,
    subst_fstT, subst_sndT, subst_ap2, pw, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have read : Γ ⊢[PRAAx] sndT (parameters P N W) ≐ pairT N W := snd_pair P (pairT N W)
  exact congrMonus (congrSucc (fst_pair P (pairT N W)))
    (congrMul (congrAp2 powF ((congrFst read).eqTrans (fst_pair N W)) (.eqRefl i))
      ((congrSnd read).eqTrans (snd_pair N W)))

private theorem successor_power_strict (W N : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lt (pw W N) (pw (succ W) N) := by
  let e := pred N
  have id := Common.pos_of_one_le hN
  have left : Γ ⊢[PRAAx] pw W N ≐ pw W e*W :=
    (congrAp2 powF id (.eqRefl W)).eqTrans (pw_succ W e)
  have right : Γ ⊢[PRAAx] pw (succ W) N ≐ pw (succ W) e*succ W :=
    (congrAp2 powF id (.eqRefl (succ W))).eqTrans (pw_succ (succ W) e)
  have strict := Order.mul_lt_mul_left (pw_one_le hW e) (le_refl (succ W))
  exact lt_congr left.eqSymm right.eqSymm
    (lt_of_lt_of_le strict (mul_le_mul_right (succ W) (pw_le_pw e (le_succ_self W))))

/-- The bounded search constructs a positive side and pays the two
original inequalities for the box size. -/
theorem side_bounds (P N W : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hN : Γ ⊢[PRAAx] le one N)
    (lo : Γ ⊢[PRAAx] le W P) (hi : Γ ⊢[PRAAx] le P (pw W N)) :
    let H := side P N W
    Γ ⊢[PRAAx] le one H ⋏ le H W ⋏ le (pw H N*W) P ⋏ lt P (pw (succ H) N*W) := by
  intro H
  let e := firstOutside P N W
  let args := parameters P N W
  let cap := succ (succ W)
  have before : Γ ⊢[PRAAx] lt P (pw (succ W) N*W) :=
    lt_of_le_of_lt hi (lt_of_lt_of_le (successor_power_strict W N hW hN)
      (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (pw (succ W) N) hW)))
  have candidate := (overflow_at P N W (succ W)).eqTrans before
  have found := Search.search_found (N := cap) candidate (le_refl cap)
  have past : Γ ⊢[PRAAx] lt P (pw e N*W) :=
    (overflow_at P N W e).eqSymm.eqTrans found.andE₂.andE₁
  have eTwo : Γ ⊢[PRAAx] le two e := by
    refine .orE (lt_or_le one e) Prf.hyp0 ?_
    have capOne : (le e one :: Γ) ⊢[PRAAx] le (pw e N*W) W :=
      le_congr (.eqRefl _) (one_mul W) (mul_le_mul_right W (le_congr (.eqRefl _) (pw_base_one N)
        (pw_le_pw N Prf.hyp0)))
    exact le_lt_absurd _ (le_trans capOne lo.wk) past.wk
  have eRead : Γ ⊢[PRAAx] e ≐ succ H := Common.pos_of_one_le (le_trans Common.one_le_two eTwo)
  have H₁ : Γ ⊢[PRAAx] le one H := Common.le_of_lt_succ (le_congr (.eqRefl _) eRead eTwo)
  have H₂ : Γ ⊢[PRAAx] le H W := Common.le_of_lt_succ (le_congr eRead (.eqRefl _) found.andE₂.andE₂)
  have earlier : Γ ⊢[PRAAx] lt H e := le_congr (.eqRefl _) eRead.eqSymm (le_refl _)
  have absent := Search.search_minimal (f := overflow) (N := cap) (x := args) earlier
  have fit : Γ ⊢[PRAAx] le (pw H N*W) P := by
    refine .orE (lt_or_le P (pw H N*W)) ?_ Prf.hyp0
    exact .botE _ (absent.wk.impE ((overflow_at P N W H).eqTrans Prf.hyp0))
  have top := lt_congr (.eqRefl _) (congrMul (congrAp2 powF (.eqRefl N) eRead) (.eqRefl W)) past
  exact .andI H₁ (.andI H₂ (.andI fit top))

/-- The original radix-room condition pays the full counting factor. -/
theorem shell_count_room (N W l : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hl : Γ ⊢[PRAAx] le one l)
    (room : Γ ⊢[PRAAx] le (pw (two*l) N) W) :
    Γ ⊢[PRAAx] le (num 3*l*N*pw two N) (pw W (num 3)) := by
  let B := two*l
  let e := pred N
  have bTwo : Γ ⊢[PRAAx] le two B :=
    le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two hl)
  have nRead := Common.pos_of_one_le hN
  have nPower : Γ ⊢[PRAAx] le N (pw B e) :=
    le_trans (le_congr nRead.eqSymm (.eqRefl _) (amplitude_reserve e)) (pw_le_pw e bTwo)
  have bWidth : Γ ⊢[PRAAx] le (B*N) W := le_trans
    (le_congr (.eqRefl _) ((mul_comm B _).eqTrans ((pw_succ B e).eqSymm.eqTrans
      (congrAp2 powF nRead.eqSymm (.eqRefl B)))) (mul_le_mul_left B nPower)) room
  have bBinary := le_trans (pw_le_pw N bTwo) room
  have hTwo : Γ ⊢[PRAAx] le two W := le_trans (le_base_pw hN) bBinary
  have threeFour : Γ ⊢[PRAAx] le (num 3) (num 4) := le_succ_self (num 3)
  have step : Γ ⊢[PRAAx] le (num 3*l*N*pw two N) (two*((B*N)*pw two N)) :=
    le_congr (.eqRefl _) (by dsimp only [B]; ipra_ring)
      (mul_le_mul_right (pw two N) (mul_le_mul_right N (mul_le_mul_right l threeFour)))
  have cube : Γ ⊢[PRAAx] W*(W*W) ≐ pw W (num 3) :=
    (congrMul (.eqRefl _) (Common.pw_two W).eqSymm).eqTrans
      ((mul_comm _ _).eqTrans (pw_succ W two).eqSymm)
  exact le_trans step (le_congr (.eqRefl _) cube
    (Common.mul_le_mul hTwo (Common.mul_le_mul bWidth bBinary)))

/-- The computed shell fits the original radix, with enough live
places to pay the sixth-power place ratio. -/
theorem selected_shell_budget (P N W l : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hN : Γ ⊢[PRAAx] le one N)
    (lo : Γ ⊢[PRAAx] le W P) (hi : Γ ⊢[PRAAx] le P (pw W N))
    (hl : Γ ⊢[PRAAx] le one l) (radixRoom : Γ ⊢[PRAAx] le (pw (two*l) N) W) :
    let H := side P N W
    let B := two*l*H
    let C := shellCount N H
    Γ ⊢[PRAAx] le one H ⋏ le (pw B N) P ⋏ le (num 3*l*P) (pw W (num 6)*C) := by
  intro H B C
  have bounds := side_bounds P N W hW hN lo hi
  have hH := bounds.andE₁
  have fit : Γ ⊢[PRAAx] le (pw B N) P := le_trans
    (le_congr (pw_mul_bases (two*l) H N).eqSymm (mul_comm _ _) (mul_le_mul_right (pw H N) radixRoom))
    bounds.andE₂.andE₂.andE₁
  have doubled : Γ ⊢[PRAAx] le (succ H) (two*H) :=
    le_congr (succ_eq_add_one H).eqSymm (by ipra_ring) (add_le_add_left H hH)
  have expanded := le_congr (.eqRefl _) (pw_mul_bases two H N) (pw_le_pw N doubled)
  have field := le_trans (le_of_lt bounds.andE₂.andE₂.andE₂) (mul_le_mul_right W expanded)
  have shell := (shell_cardinality N H hN hH).andE₂
  have weighted : Γ ⊢[PRAAx] le (num 3*l*P) ((num 3*l*N*pw two N)*(H*H)*W*C) :=
    le_trans (mul_le_mul_left (num 3*l) field)
      (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 3*l*pw two N*W) shell))
  have countRoom := shell_count_room N W l hN hl radixRoom
  have large : Γ ⊢[PRAAx] le ((num 3*l*N*pw two N)*(H*H)*W*C) ((pw W (num 3)*(W*W))*W*C) :=
    mul_le_mul_right C (mul_le_mul_right W (Common.mul_le_mul countRoom
      (Common.mul_le_mul bounds.andE₂.andE₁ bounds.andE₂.andE₁)))
  have fifth : Γ ⊢[PRAAx] pw W (num 3)*(W*W) ≐ pw W (num 5) :=
    (congrMul (.eqRefl _) (Common.pw_two W).eqSymm).eqTrans
      ((pw_add W (num 3) two).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl W)))
  have read : Γ ⊢[PRAAx] ((pw W (num 3)*(W*W))*W)*C ≐ pw W (num 6)*C :=
    congrMul ((congrMul fifth (.eqRefl W)).eqTrans (pw_succ W (num 5)).eqSymm) (.eqRefl C)
  exact .andI hH (.andI fit (le_trans weighted (le_congr (.eqRefl _) read large)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendShellScale
