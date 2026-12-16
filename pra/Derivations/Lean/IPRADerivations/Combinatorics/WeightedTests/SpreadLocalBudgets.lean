import IPRADerivations.Combinatorics.WeightedTests.SpreadFourthBudgets
import IPRADerivations.Combinatorics.WeightedTests.SpreadComputedRates

/-! # Local moment bounds for computed weights

In the same class all entries share a gain and labels are at most
one. Mixed entries use the low estimate or supply a positive rank
for the fifth-power estimate. Each pair may multiply its gain and
moment by the same positive integer to clear both rational gauges. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {r : Rates} {tag : PTm 2} {N x t e₀ v₀ C₀ b m M I j R e u v : PTm n}

private theorem move_factor {A D B B' e' : PTm n} (h : Γ ⊢[PRAAx] budget t j A D B e)
    (eq : Γ ⊢[PRAAx] B * e ≐ B' * e') : Γ ⊢[PRAAx] budget t j A D B' e' :=
  le_congr (.eqRefl _) (congrAp2 powF (.eqRefl _) eq) h

def sameScale (e₀ v₀ C₀ e u v T : PTm n) :=
  le one T ⋏ e ≐ e₀ * T ⋏ le (v₀ * u) (v * C₀ * T)

def sameAt (e₀ v₀ C₀ j R e u v : PTm n) :=
  R ≐ one ⋏ le j one ⋏ Fm.ex (sameScale (Syn.shift e₀) (Syn.shift v₀) (Syn.shift C₀)
    (Syn.shift e) (Syn.shift u) (Syn.shift v) (var 0))

def sameRows (r : Rates) (tag : PTm 2) (N x e₀ v₀ C₀ : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le one (inst2 r.v (var 0) (Syn.shift x)) ⋏
    le one (inst2 r.d (var 0) (Syn.shift x)) ⋏
    sameAt (Syn.shift e₀) (Syn.shift v₀) (Syn.shift C₀) (inst2 tag (var 0) (Syn.shift x))
      (inst2 r.R (var 0) (Syn.shift x)) (inst2 r.e (var 0) (Syn.shift x))
      (inst2 r.u (var 0) (Syn.shift x)) (inst2 r.v (var 0) (Syn.shift x)))

ipra_subst sameScale
ipra_subst sameAt [Syn.shift_subst,Syn.subst_shift]
ipra_subst sameRows [Syn.shift_subst,Syn.subst_shift]

theorem sameAt_intro {T : PTm n} (hR : Γ ⊢[PRAAx] R ≐ one) (hj : Γ ⊢[PRAAx] le j one)
    (hT : Γ ⊢[PRAAx] le one T) (ee : Γ ⊢[PRAAx] e ≐ e₀ * T)
    (moment : Γ ⊢[PRAAx] le (v₀ * u) (v * C₀ * T)) :
    Γ ⊢[PRAAx] sameAt e₀ v₀ C₀ j R e u v := by
  refine .andI hR (.andI hj (.exI T ?_))
  simp only [subst_sameScale,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  exact .andI hT (.andI ee moment)

theorem same_budget (ht : Γ ⊢[PRAAx] le one t) (he : Γ ⊢[PRAAx] le one e₀)
    (h : Γ ⊢[PRAAx] sameAt e₀ v₀ C₀ j R e u v) :
    Γ ⊢[PRAAx] le one e ⋏ budget t j (e₀ * v₀) (R * u) (v * (t * t * C₀)) e := by
  unfold sameAt at h
  have hR := h.andE₁
  have hj := h.andE₂.andE₁
  ipra_obtain scaled := h.andE₂.andE₂ with [ht,he,hR,hj] using [subst_budget,subst_sameScale]
  unfold sameScale at scaled
  ipra_rcases scaled as ⟨hT,ee,moment⟩
  ipra_rw [hR,ee,one_mul] using [subst_budget]
  exact .andI (Common.one_le_mul _ _ he hT)
    (move_factor (budget_same (Syn.shift e₀) ht hj moment) (by unfold Syn.shift; ipra_ring))

theorem localCosts_same (ht : Γ ⊢[PRAAx] le one t) (he : Γ ⊢[PRAAx] le one e₀)
    (h : Γ ⊢[PRAAx] r.sameRows tag N x e₀ v₀ C₀) :
    Γ ⊢[PRAAx] r.localCosts tag N t x (e₀ * v₀) (t * t * C₀) := by
  unfold localCosts
  ipra_enter [hi] with [ht,he] using [subst_inst2,subst_budget]
  have row := h.allOpen.wk.impE hi
  exact .andI row.andE₁ (.andI row.andE₂.andE₁ (same_budget ht he row.andE₂.andE₂))

def growingScale (b m M e u C i T : PTm n) :=
  le one T ⋏ e ≐ pw (pw M m) i * T ⋏ le (pw (pw b (num 5)) m * u) (pw M m * (C * T))

def growingAt (b m M j R e u C i : PTm n) :=
  le one i ⋏ le j (i + one) ⋏ R ≐ pw (pw two m) i ⋏
    Fm.ex (growingScale (Syn.shift b) (Syn.shift m) (Syn.shift M) (Syn.shift e)
      (Syn.shift u) (Syn.shift C) (Syn.shift i) (var 0))

def mixedAt (b m M j R e u C : PTm n) :=
  (j ≐ zero ⋏ R ≐ one ⋏ le one e ⋏ le (pw (pw b m) (num 4) * u) (C * e)) ⋎
  Fm.ex (growingAt (Syn.shift b) (Syn.shift m) (Syn.shift M) (Syn.shift j)
    (Syn.shift R) (Syn.shift e) (Syn.shift u) (Syn.shift C) (var 0))

def mixedRows (r : Rates) (tag : PTm 2) (N x b m M I : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le one (inst2 r.v (var 0) (Syn.shift x)) ⋏
    le one (inst2 r.d (var 0) (Syn.shift x)) ⋏
    mixedAt (Syn.shift b) (Syn.shift m) (Syn.shift M) (inst2 tag (var 0) (Syn.shift x))
      (inst2 r.R (var 0) (Syn.shift x)) (inst2 r.e (var 0) (Syn.shift x))
      (inst2 r.u (var 0) (Syn.shift x)) (inst2 r.v (var 0) (Syn.shift x) * Syn.shift I))

ipra_subst growingScale
ipra_subst growingAt [Syn.shift_subst,Syn.subst_shift]
ipra_subst mixedAt [Syn.shift_subst,Syn.subst_shift]
ipra_subst mixedRows [Syn.shift_subst,Syn.subst_shift]

theorem mixedAt_low {C : PTm n} (hj : Γ ⊢[PRAAx] j ≐ zero) (hR : Γ ⊢[PRAAx] R ≐ one)
    (he : Γ ⊢[PRAAx] le one e) (low : Γ ⊢[PRAAx] le (pw (pw b m) (num 4) * u) (C * e)) :
    Γ ⊢[PRAAx] mixedAt b m M j R e u C :=
  .orI₁ (.andI hj (.andI hR (.andI he low)))

theorem mixedAt_growing {C i T : PTm n} (hi : Γ ⊢[PRAAx] le one i)
    (hj : Γ ⊢[PRAAx] le j (i + one)) (hR : Γ ⊢[PRAAx] R ≐ pw (pw two m) i)
    (hT : Γ ⊢[PRAAx] le one T) (he : Γ ⊢[PRAAx] e ≐ pw (pw M m) i * T)
    (ratio : Γ ⊢[PRAAx] le (pw (pw b (num 5)) m * u) (pw M m * (C * T))) :
    Γ ⊢[PRAAx] mixedAt b m M j R e u C := by
  refine .orI₂ (.exI i ?_)
  simp only [subst_growingAt,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  refine .andI hi (.andI hj (.andI hR (.exI T ?_)))
  simp only [subst_growingScale,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  exact .andI hT (.andI he ratio)

theorem growing_budget {C i : PTm n} (hb : Γ ⊢[PRAAx] le two b) (hM : Γ ⊢[PRAAx] le (b * b) M)
    (h : Γ ⊢[PRAAx] growingAt b m M j R e u C i) :
    Γ ⊢[PRAAx] le one e ⋏ budget (pw b m) j (pw b m) (R * u) C e := by
  unfold growingAt at h
  have hi := h.andE₁
  have hj := h.andE₂.andE₁
  have hR := h.andE₂.andE₂.andE₁
  ipra_obtain scaled := h.andE₂.andE₂.andE₂ with [hb,hM,hi,hj,hR] using
    [subst_budget,subst_ap2,subst_growingScale]
  unfold growingScale at scaled
  ipra_rcases scaled as ⟨hT,he,ratio⟩
  have pos := le_trans Common.one_le_two hb
  have hp := le_trans (Common.one_le_mul _ _ pos pos) hM
  ipra_rw [hR,he] using [subst_budget]
  exact .andI (Common.one_le_mul _ _ (pw_one_le (pw_one_le hp _) _) hT)
    (move_factor (budget_ratio hb hM ratio hi hj) (by ipra_ring))

theorem mixed_budget {C : PTm n} (hb : Γ ⊢[PRAAx] le two b) (hM : Γ ⊢[PRAAx] le (b * b) M)
    (h : Γ ⊢[PRAAx] mixedAt b m M j R e u C) :
    Γ ⊢[PRAAx] le one e ⋏ budget (pw b m) j (pw b m) (R * u) C e := by
  unfold mixedAt at h
  ipra_rcases h as ⟨hj,hR,he,low⟩ | ⟨high⟩ with [hb,hM] using [subst_budget,subst_ap2]
  · ipra_rw [hR,one_mul] using [subst_budget]
    exact .andI he (move_factor (budget_low (pw_one_le (le_trans Common.one_le_two hb) m) hj low)
      (Common.mul_one_right _))
  exact growing_budget hb hM high

theorem localCosts_mixed (hb : Γ ⊢[PRAAx] le two b) (hM : Γ ⊢[PRAAx] le (b * b) M)
    (h : Γ ⊢[PRAAx] r.mixedRows tag N x b m M I) :
    Γ ⊢[PRAAx] r.localCosts tag N (pw b m) x (pw b m) I := by
  unfold localCosts
  ipra_enter [hi] with [hb,hM] using [subst_inst2,subst_budget,subst_ap2]
  have row := h.allOpen.wk.impE hi
  exact .andI row.andE₁ (.andI row.andE₂.andE₁ (mixed_budget hb hM row.andE₂.andE₂))

#print axioms localCosts_same
#print axioms localCosts_mixed

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates
