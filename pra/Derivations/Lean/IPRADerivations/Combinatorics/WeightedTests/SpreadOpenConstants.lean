import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenTable

/-! # The place estimates and positivity for the computed table -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 9900

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace PlaceTable

variable {y f i : PTm n}

def inputs (s : PlaceTable) (f y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    let M := inst2 s.scale (var 0) (Syn.shift y)
    let D := inst2 s.den (var 0) (Syn.shift y)
    le one D ⋏ le D M ⋏ le M (D*pw (inst1 s.base (Syn.shift y)) (num 23)) ⋏
      le one (inst2 s.degree (var 0) (Syn.shift y)))

ipra_subst inputs [Syn.shift_subst,Syn.subst_shift,subst_inst1]

theorem costs (s : PlaceTable)
    (hb : Γ ⊢[PRAAx] le one (inst1 s.base y))
    (hk : Γ ⊢[PRAAx] le one (inst1 s.order y))
    (hn : Γ ⊢[PRAAx] le one (inst1 s.prime y))
    (cap : Γ ⊢[PRAAx] le (inst1 s.prime y) (pw (inst1 s.base y) (num 60*s.width y)))
    (data : Γ ⊢[PRAAx] s.inputs f y) :
    Γ ⊢[PRAAx] placeCosts s.top s.degree s.bottom s.unit s.count
      (s.frame columnDen) (s.frame columnNum) y f (s.width y) (inst1 s.order y) (inst1 s.base y) := by
  unfold placeCosts
  ipra_enter [hi] with [hb,hk,hn,cap] using [subst_inst1,subst_width]
  rw [top_at,bottom_at,frame_at,frame_at]
  have h := data.allOpen.wk.impE hi
  exact rational_place _ _ _ hb hk h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁ hn cap

theorem positive (s : PlaceTable)
    (hn : Γ ⊢[PRAAx] le one (inst1 s.prime y))
    (data : Γ ⊢[PRAAx] s.inputs f y) :
    Γ ⊢[PRAAx] le one (ap2 (prodF s.bottom) f y) ⋏ le one (ap2 (prodF s.degree) f y) ⋏
      le one (ap2 (prodF (s.frame columnNum)) f y) := by
  refine .andI ?_ (.andI ?_ ?_)
  · ipra_prod_pos [hi] with [hn] using [subst_inst1]
    rw [bottom_at]
    have h := data.allOpen.wk.impE hi
    exact (cost_positive _ _ h.andE₁ h.andE₂.andE₁ hn h.andE₂.andE₂.andE₂).andE₁
  · ipra_prod_pos [hi]
    exact (data.allOpen.wk.impE hi).andE₂.andE₂.andE₂
  · ipra_prod_pos [hi] with [hn] using [subst_inst1]
    rw [frame_at]
    have h := data.allOpen.wk.impE hi
    exact (cost_positive _ _ h.andE₁ h.andE₂.andE₁ hn h.andE₂.andE₂.andE₂).andE₂

#print axioms costs
#print axioms positive

end PlaceTable
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
