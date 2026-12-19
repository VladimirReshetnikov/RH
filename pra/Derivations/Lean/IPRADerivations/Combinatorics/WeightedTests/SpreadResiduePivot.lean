import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueLine
import IPRADerivations.Foundations.ConstantRadixPacking
import IPRADerivations.Core.LogicTactics

/-! # A line through a normalized kernel vector

Pack the coordinates of a scalar multiple in base q. An arbitrary
coordinate with value one recovers the scalar by quotient and remainder.
This argument works over any modulus with a normalized pivot. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueLine (code line lines singular)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueSingular (kernel_at rank_drop)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueInjection (embeds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def digit (q v i : PTm n) := rem (quo v (pw q i)) q

ipra_subst digit

def scaledDigit : PTm 2 :=
  let q := fstT (var 1)
  let av := sndT (var 1)
  rem (fstT av * digit q (sndT av) (var 0)) q

def scaled (q k v a : PTm n) := packed scaledDigit k (pairT q (pairT a v)) q

ipra_subst scaled [subst_packed]

theorem scaledDigit_at (q v a i : PTm n) :
    Γ ⊢[PRAAx] inst2 scaledDigit i (pairT q (pairT a v)) ≐ rem (a*digit q v i) q := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT q (pairT a v)] scaledDigit ≐ _
  simp only [scaledDigit,subst_ap2,PTm.subst_mul,subst_digit,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_ap2,subst_digit]

private theorem bounded (k v a : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      lt (inst2 scaledDigit (var 0) (Syn.shift (pairT q (pairT a v)))) (Syn.shift q)) := by
  ipra_enter [_hi] with [hq]
  exact lt_congr (scaledDigit_at _ _ _ _).eqSymm (.eqRefl _) (div_mod_at (Common.pos_of_one_le hq)).andE₂

theorem scaled_lt (k v a : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (scaled q k v a) (pw q k) :=
  packed_lt _ _ _ _ (bounded k v a hq)

theorem scaled_at (v a : PTm n) {q k i : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] digit q (scaled q k v a) i ≐ rem (a*digit q v i) q :=
  (packed_digit _ _ _ _ _ (bounded k v a hq) hi).eqTrans (scaledDigit_at _ _ _ _)

theorem recover {q k v a i : PTm n} (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i k) (unit : Γ ⊢[PRAAx] digit q v i ≐ one)
    (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] digit q (scaled q k v a) i ≐ a := by
  refine (scaled_at v a hq hi).eqTrans ?_
  ipra_rw [unit,Common.mul_one_right _]
  exact (Division.div_mod_of_lt (Common.pos_of_one_le hq) ha).andE₂

#print axioms recover

/-- The four slots of W give the modulus, width, pivot and vector for a row. -/
def forward (W : PTm 2) : PTm 2 :=
  scaled (inst2 W zero (var 1)) (inst2 W one (var 1)) (inst2 W (num 3) (var 1)) (var 0)

def reverse (W : PTm 2) : PTm 2 :=
  digit (inst2 W zero (var 1)) (var 0) (inst2 W two (var 1))

theorem forward_at (W : PTm 2) (a x : PTm n) :
    inst2 (forward W) a x = scaled (inst2 W zero x) (inst2 W one x) (inst2 W (num 3) x) a := by
  change Syn.subst ![a,x] (forward W) = _
  simp [forward,subst_scaled,subst_inst2]

theorem reverse_at (W : PTm 2) (w x : PTm n) :
    inst2 (reverse W) w x = digit (inst2 W zero x) w (inst2 W two x) := by
  change Syn.subst ![w,x] (reverse W) = _
  simp [reverse,subst_digit,subst_inst2]

def stableVector (K : PTm 2) (q k s z v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift q) ⟶
    le (inst2 K (Syn.shift s) (pairT (Syn.shift v) (Syn.shift z)))
      (inst2 K (Syn.shift s) (pairT (scaled (Syn.shift q) (Syn.shift k) (Syn.shift v) (var 0))
        (Syn.shift z))))

def stable (K : PTm 2) (q k s z : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift k)) ⟶
    stableVector K (Syn.shift q) (Syn.shift k) (Syn.shift s) (Syn.shift z) (var 0))

ipra_subst stableVector [Syn.shift_subst,Syn.subst_shift]
ipra_subst stable [Syn.shift_subst,Syn.subst_shift]

theorem closed {K : PTm 2} {q k s z v a : PTm n}
    (h : Γ ⊢[PRAAx] stable K q k s z) (hv : Γ ⊢[PRAAx] lt v (pw q k))
    (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] le (inst2 K s (pairT v z)) (inst2 K s (pairT (scaled q k v a) z)) := by
  have st : Γ ⊢[PRAAx] stableVector K q k s z v := by
    ipra_elim h at v with [hv] using [stable,subst_stableVector]
  ipra_elim st at a with [ha] using [stableVector,subst_scaled]

def selected (W K bad : PTm 2) (q k s z : PTm n) :=
  let x := code s z
  let j := inst2 W two x
  let v := inst2 W (num 3) x
  neg (inst2 bad s z ≐ zero) ⟶
    (inst2 W zero x ≐ q) ⋏ (inst2 W one x ≐ k) ⋏
    lt j k ⋏ (digit q v j ≐ one) ⋏ lt v (pw q k) ⋏ le (inst2 bad s z) (inst2 K s (pairT v z))

ipra_subst selected

theorem pivot_line {W K bad : PTm 2} {q k s z : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (st : Γ ⊢[PRAAx] stable K q k s z)
    (sel : Γ ⊢[PRAAx] selected W K bad q k s z) :
    Γ ⊢[PRAAx] line K bad (forward W) (reverse W) (pw q k) q s z := by
  unfold line embeds
  ipra_enter [ne,ha] with [hq,st,sel] using [subst_stable,subst_selected]
  have h := sel.impE ne
  ipra_rcases h as ⟨modulus,width,hj,unit,hv,hk⟩
  rw [reverse_at,forward_at,inst2_colB,kernel_at]
  ipra_rw [modulus,width] using [subst_digit,subst_scaled,subst_inst2]
  refine .andI (scaled_lt _ _ _ hq) (.andI (recover hq hj unit ha) ?_)
  unfold AnalyticNumberTheory.GRH.SpreadResidueLine.code
  ipra_rw [fst_pair _ _,snd_pair _ _] using [subst_inst2,subst_scaled]
  exact le_trans hk (closed st hv ha)

#print axioms pivot_line

def witnesses (W K bad : PTm 2) (G q k z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶
    stable K (Syn.shift q) (Syn.shift k) (var 0) (Syn.shift z) ⋏
    selected W K bad (Syn.shift q) (Syn.shift k) (var 0) (Syn.shift z))

ipra_subst witnesses [Syn.shift_subst,Syn.subst_shift]

theorem pivot_drop {W K bad : PTm 2} {G q k z : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] witnesses W K bad G q k z) :
    Γ ⊢[PRAAx] rank_drop K bad G (pw q k) q z := by
  apply singular K bad (forward W) (reverse W)
  unfold lines
  ipra_enter [hs] with [hq]
  have a := h.allOpen.wk.impE hs
  exact pivot_line hq a.andE₁ a.andE₂

#print axioms pivot_drop

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
