import IPRADerivations.Combinatorics.WeightedTests.SpreadFourthBudgets
import IPRADerivations.Combinatorics.WeightedTests.SpreadComputedRates

/-! # Local moment bounds for computed weights

In the same class all entries share a gain and labels are at most
one. For mixed classes, each entry either uses the low estimate or
supplies its own positive rank for the sixth-power estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {r : Rates} {tag : PTm 2} {N x t e₀ v₀ C₀ b m M I j R e u v : PTm n}

def sameAt (e₀ v₀ C₀ j R e u v : PTm n) :=
  R ≐ one ⋏ e ≐ e₀ ⋏ le j one ⋏ le (v₀ * u) (v * C₀)

def sameRows (r : Rates) (tag : PTm 2) (N x e₀ v₀ C₀ : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le one (inst2 r.v (var 0) (Syn.shift x)) ⋏
    le one (inst2 r.d (var 0) (Syn.shift x)) ⋏
    sameAt (Syn.shift e₀) (Syn.shift v₀) (Syn.shift C₀) (inst2 tag (var 0) (Syn.shift x))
      (inst2 r.R (var 0) (Syn.shift x)) (inst2 r.e (var 0) (Syn.shift x))
      (inst2 r.u (var 0) (Syn.shift x)) (inst2 r.v (var 0) (Syn.shift x)))

ipra_subst sameAt
ipra_subst sameRows [Syn.shift_subst,Syn.subst_shift]

theorem same_budget (ht : Γ ⊢[PRAAx] le one t) (he : Γ ⊢[PRAAx] le one e₀)
    (h : Γ ⊢[PRAAx] sameAt e₀ v₀ C₀ j R e u v) :
    Γ ⊢[PRAAx] le one e ⋏ budget t j (e₀ * v₀) (R * u) (v * (t * t * C₀)) e := by
  unfold sameAt at h
  ipra_rcases h as ⟨hR,ee,hj,moment⟩
  have swap : Γ ⊢[PRAAx] v * (t * t * C₀) ≐ t * t * (v * C₀) := by ipra_ring
  ipra_rw [hR,ee,one_mul,swap] using [subst_budget]
  exact .andI he (budget_same e₀ ht hj moment)

theorem localCosts_same (ht : Γ ⊢[PRAAx] le one t) (he : Γ ⊢[PRAAx] le one e₀)
    (h : Γ ⊢[PRAAx] r.sameRows tag N x e₀ v₀ C₀) :
    Γ ⊢[PRAAx] r.localCosts tag N t x (e₀ * v₀) (t * t * C₀) := by
  unfold localCosts
  ipra_enter [hi] with [ht,he] using [subst_inst2,subst_budget]
  have row := h.allOpen.wk.impE hi
  exact .andI row.andE₁ (.andI row.andE₂.andE₁ (same_budget ht he row.andE₂.andE₂))

def growingAt (b m M j R e u C i : PTm n) :=
  le one i ⋏ le j (i + one) ⋏ R ≐ pw (pw two m) i ⋏ e ≐ pw (pw M m) i ⋏
    le (pw (pw b (num 6)) m * u) (pw M m * C)

def mixedAt (b m M j R e u C : PTm n) :=
  (j ≐ zero ⋏ R ≐ one ⋏ e ≐ one ⋏ le (pw (pw b m) (num 4) * u) C) ⋎
  Fm.ex (growingAt (Syn.shift b) (Syn.shift m) (Syn.shift M) (Syn.shift j)
    (Syn.shift R) (Syn.shift e) (Syn.shift u) (Syn.shift C) (var 0))

def mixedRows (r : Rates) (tag : PTm 2) (N x b m M I : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le one (inst2 r.v (var 0) (Syn.shift x)) ⋏
    le one (inst2 r.d (var 0) (Syn.shift x)) ⋏
    mixedAt (Syn.shift b) (Syn.shift m) (Syn.shift M) (inst2 tag (var 0) (Syn.shift x))
      (inst2 r.R (var 0) (Syn.shift x)) (inst2 r.e (var 0) (Syn.shift x))
      (inst2 r.u (var 0) (Syn.shift x)) (inst2 r.v (var 0) (Syn.shift x) * Syn.shift I))

ipra_subst growingAt
ipra_subst mixedAt [Syn.shift_subst,Syn.subst_shift]
ipra_subst mixedRows [Syn.shift_subst,Syn.subst_shift]

theorem growing_budget {C i : PTm n} (hb : Γ ⊢[PRAAx] le two b) (hM : Γ ⊢[PRAAx] le (b * b) M)
    (h : Γ ⊢[PRAAx] growingAt b m M j R e u C i) :
    Γ ⊢[PRAAx] le one e ⋏ budget (pw b m) j (pw b m) (R * u) C e := by
  unfold growingAt at h
  ipra_rcases h as ⟨hi,hj,hR,he,ratio⟩
  have pos := le_trans Common.one_le_two hb
  have hp := le_trans (Common.one_le_mul _ _ pos pos) hM
  ipra_rw [hR,he] using [subst_budget]
  exact .andI (pw_one_le (pw_one_le hp m) i) (budget_ratio hb hM ratio hi hj)

theorem mixed_budget {C : PTm n} (hb : Γ ⊢[PRAAx] le two b) (hM : Γ ⊢[PRAAx] le (b * b) M)
    (h : Γ ⊢[PRAAx] mixedAt b m M j R e u C) :
    Γ ⊢[PRAAx] le one e ⋏ budget (pw b m) j (pw b m) (R * u) C e := by
  unfold mixedAt at h
  ipra_rcases h as ⟨hj,hR,he,low⟩ | ⟨high⟩ with [hb,hM] using [subst_budget,subst_ap2]
  · ipra_rw [hR,he,one_mul] using [subst_budget]
    exact .andI (le_refl one) (budget_low (pw_one_le (le_trans Common.one_le_two hb) m) hj low)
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
