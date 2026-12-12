import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussTwiceRecovery

/-! For q ≥ 4 two quotient bits fit into one q-ary digit.
Retain all later digits intact. The resulting code has length d−w
and the first w places encode the 2w potentially ambiguous digits. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_lt packed_digit subst_packed)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Doubled

def top (q h j : PTm n) := quo (two*digit q h j) q

def slot (q w h j : PTm n) :=
  sel (eqb (monus w j) zero) (digit q h (w+j)) (two*top q h j+top q h (w+j))

def channel (A : System) : PTm 2 :=
  let x := sndT (var 1)
  slot (inst1 A.q x) (width (inst1 A.f x)) (fstT (var 1)) (var 0)

def code (A : System) : PTm 2 :=
  packed (channel A) (inst1 (tail A) (var 1)) (pairT (var 0) (var 1)) (inst1 A.q (var 1))

ipra_subst top [subst_digit]
ipra_subst slot [subst_top,subst_digit,sel]

theorem top_lt (q h j : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] lt (top q h j) two := by
  have p := Common.pos_of_two_le hq
  exact Division.quo_lt_of_lt_mul p (lt_congr (.eqRefl _) (mul_comm _ _)
    (Order.mul_lt_mul_left Common.one_le_two (div_mod_at p).andE₂))

theorem early (q w h j : PTm n) (hj : Γ ⊢[PRAAx] lt j w) :
    Γ ⊢[PRAAx] slot q w h j ≐ two*top q h j+top q h (w+j) :=
  sel_zero (eqb_of_ne (.impI (le_lt_absurd _ Prf.hyp0 hj.wk)))

theorem late (q w h j : PTm n) (hj : Γ ⊢[PRAAx] le w j) :
    Γ ⊢[PRAAx] slot q w h j ≐ digit q h (w+j) :=
  sel_one (eqb_of_eq hj)

theorem slot_lt (q w h j : PTm n) (hq : Γ ⊢[PRAAx] le (two*two) q) :
    Γ ⊢[PRAAx] lt (slot q w h j) q := by
  have p : Γ ⊢[PRAAx] le two q := by ipra_le! with [hq]
  ipra_rcases lt_or_le j w as u | v with [p,hq]
  · refine lt_congr (early q w h j u).eqSymm (.eqRefl _) (le_trans ?_ hq)
    exact lt_congr (congrAdd (mul_comm _ _) (.eqRefl _)) (.eqRefl _)
      (Order.mul_add_lt_mul (top_lt _ _ _ p) (top_lt _ _ _ p))
  · exact lt_congr (late q w h j v).eqSymm (.eqRefl _) (div_mod_at (Common.pos_of_two_le p)).andE₂

theorem channel_at (A : System) (h j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (channel A) j (pairT h x) ≐
      slot (inst1 A.q x) (width (inst1 A.f x)) h j := by
  ipra_eval [channel,subst_slot,subst_width]

theorem code_at (A : System) (h x : PTm n) :
    inst2 (code A) h x = packed (channel A) (inst1 (tail A) x) (pairT h x) (inst1 A.q x) := by
  change Syn.subst ![h,x] (code A) = _
  simp only [code,subst_packed,subst_inst1,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem valid (A : System) (h x : PTm n) (hq : Γ ⊢[PRAAx] le (two*two) (inst1 A.q x)) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (inst1 (tail A) x)) ⟶
      lt (inst2 (channel A) (var 0) (Syn.shift (pairT h x))) (Syn.shift (inst1 A.q x))) := by
  ipra_enter [_hj] with [hq] using [subst_inst1]
  ipra_rw [channel_at]
  exact slot_lt _ _ _ _ hq

theorem read (A : System) (h j x : PTm n) (hq : Γ ⊢[PRAAx] le (two*two) (inst1 A.q x))
    (hj : Γ ⊢[PRAAx] lt j (inst1 (tail A) x)) :
    Γ ⊢[PRAAx] digit (inst1 A.q x) (inst2 (code A) h x) j ≐
      slot (inst1 A.q x) (width (inst1 A.f x)) h j := by
  rw [code_at]
  exact (packed_digit _ _ _ _ _ (valid A h x hq) hj).eqTrans (channel_at _ _ _ _)

end Doubled

#print axioms Doubled.read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
