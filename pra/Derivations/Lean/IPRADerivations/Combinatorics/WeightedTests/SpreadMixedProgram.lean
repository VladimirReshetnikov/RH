import IPRADerivations.Combinatorics.WeightedTests.SpreadClearedGains
import IPRADerivations.Foundations.GuardedTotalization

/-! # Rates for pairs in different link classes

The rank determines both the gain and the moment. Rank zero uses
the smaller moment C / b^(4m), while positive ranks use A / v.
The entry-specific denominator T scales both numerators. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {d T rank tag : PTm 2} {config : PTm 1} {x N b m M C A v : PTm n}

def mixedData (b m M C A v : PTm n) :=
  pairT (pairT b (pairT m M)) (pairT C (pairT A v))

def mixedProgram (d T rank : PTm 2) (config : PTm 1) : Rates :=
  let y := inst1 config (var 1)
  let b := fstT (fstT y)
  let m := fstT (sndT (fstT y))
  let M := sndT (sndT (fstT y))
  let C := fstT (sndT y)
  let A := fstT (sndT (sndT y))
  let v := sndT (sndT (sndT y))
  let low := eqb rank zero
  ⟨d, pw (pw M m) rank * T, pw (pw two m) rank,
    sel low C A * T, sel low (pw (pw b m) (num 4)) v⟩

def mixedInputs (d T rank tag : PTm 2) (N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let i := inst2 rank (var 0) (Syn.shift x)
    let j := inst2 tag (var 0) (Syn.shift x)
    le one (inst2 d (var 0) (Syn.shift x)) ⋏ le one (inst2 T (var 0) (Syn.shift x)) ⋏
      ((i ≐ zero ⋏ j ≐ zero) ⋎ (le one i ⋏ le j (i+one))))

ipra_subst mixedData
ipra_subst mixedInputs [Syn.shift_subst,Syn.subst_shift]

theorem mixed_e_at (d T rank : PTm 2) (h : PTm n)
    (cfg : Γ ⊢[PRAAx] inst1 config x ≐ mixedData b m M C A v) :
    Γ ⊢[PRAAx] inst2 (mixedProgram d T rank config).e h x ≐
      pw (pw M m) (inst2 rank h x) * inst2 T h x := by
  unfold mixedData at cfg
  simp only [mixedProgram]
  ipra_eval [subst_inst1] with [cfg]

theorem mixed_R_at (d T rank : PTm 2) (h : PTm n)
    (cfg : Γ ⊢[PRAAx] inst1 config x ≐ mixedData b m M C A v) :
    Γ ⊢[PRAAx] inst2 (mixedProgram d T rank config).R h x ≐
      pw (pw two m) (inst2 rank h x) := by
  unfold mixedData at cfg
  simp only [mixedProgram]
  ipra_eval [subst_inst1] with [cfg]

theorem mixed_u_at (d T rank : PTm 2) (h : PTm n)
    (cfg : Γ ⊢[PRAAx] inst1 config x ≐ mixedData b m M C A v) :
    Γ ⊢[PRAAx] inst2 (mixedProgram d T rank config).u h x ≐
      sel (eqb (inst2 rank h x) zero) C A * inst2 T h x := by
  unfold mixedData at cfg
  simp only [mixedProgram]
  ipra_eval [subst_inst1,sel] with [cfg]

theorem mixed_v_at (d T rank : PTm 2) (h : PTm n)
    (cfg : Γ ⊢[PRAAx] inst1 config x ≐ mixedData b m M C A v) :
    Γ ⊢[PRAAx] inst2 (mixedProgram d T rank config).v h x ≐
      sel (eqb (inst2 rank h x) zero) (pw (pw b m) (num 4)) v := by
  unfold mixedData at cfg
  simp only [mixedProgram]
  ipra_eval [subst_inst1,sel] with [cfg]

private theorem mixed_entry {i j t : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hv : Γ ⊢[PRAAx] le one v)
    (ratio : Γ ⊢[PRAAx] le (pw (pw b (num 5)) m * A) (pw M m * (v*C)))
    (ht : Γ ⊢[PRAAx] le one t)
    (row : Γ ⊢[PRAAx] (i ≐ zero ⋏ j ≐ zero) ⋎ (le one i ⋏ le j (i+one))) :
    let V := sel (eqb i zero) (pw (pw b m) (num 4)) v
    Γ ⊢[PRAAx] le one V ⋏ mixedAt b m M j (pw (pw two m) i) (pw (pw M m) i*t)
      (sel (eqb i zero) C A*t) (V*C) := by
  intro V
  unfold V
  ipra_rcases row as ⟨hi,hj⟩ | ⟨hi,hj⟩ with [hb,hv,ratio,ht]
  · have h := eqb_of_eq hi
    ipra_rw* [sel_one h,hi,pw_zero,one_mul] using [subst_mixedAt]
    exact .andI (pw_one_le (pw_one_le hb m) _) (mixedAt_low hj (.eqRefl _) ht (by
      exact le_congr (by ipra_ring) (.eqRefl _) (le_refl _)))
  · have h := eqb_of_ne (OrderTactics.ne_zero_of_one_le hi)
    ipra_rw* [sel_zero h] using [subst_mixedAt]
    exact .andI hv (mixedAt_growing hi hj (.eqRefl _) ht (.eqRefl _)
      (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right t ratio)))

theorem mixedRows_program (cfg : Γ ⊢[PRAAx] inst1 config x ≐ mixedData b m M C A v)
    (hb : Γ ⊢[PRAAx] le one b) (hv : Γ ⊢[PRAAx] le one v)
    (ratio : Γ ⊢[PRAAx] le (pw (pw b (num 5)) m * A) (pw M m * (v*C)))
    (rows : Γ ⊢[PRAAx] mixedInputs d T rank tag N x) :
    Γ ⊢[PRAAx] (mixedProgram d T rank config).mixedRows tag N x b m M C := by
  unfold mixedRows
  ipra_enter [hh] with [cfg,hb,hv,ratio] using [subst_inst1,subst_mixedData,subst_mixedAt,pw,subst_ap2]
  ipra_obtain ⟨hd,ht,row⟩ := rows.allOpen.wk.impE hh
  have h := mixed_entry hb hv ratio ht row
  ipra_rw [mixed_v_at d T rank _ cfg,mixed_R_at d T rank _ cfg,
    mixed_e_at d T rank _ cfg,mixed_u_at d T rank _ cfg] using [subst_mixedAt]
  exact .andI h.andE₁ (.andI hd h.andE₂)

/-- Multiply both moments by the same count scale W. -/
theorem mixedRows_scaled {W I : PTm n} (cfg : Γ ⊢[PRAAx] inst1 config x ≐ mixedData b m M (W*I) (W*A) v)
    (hb : Γ ⊢[PRAAx] le one b)
    (bound : Γ ⊢[PRAAx] le one v ⋏ le (pw (pw b (num 5)) m * A) (pw M m * (v*I)))
    (rows : Γ ⊢[PRAAx] mixedInputs d T rank tag N x) :
    Γ ⊢[PRAAx] (mixedProgram d T rank config).mixedRows tag N x b m M (W*I) :=
  mixedRows_program cfg hb bound.andE₁
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left W bound.andE₂)) rows

#print axioms mixedRows_program
#print axioms mixedRows_scaled

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates
