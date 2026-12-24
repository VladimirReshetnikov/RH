import IPRADerivations.Analysis.LinearAlgebra.Local.RationalColumnMinimum

/-! # Global minimization of a score dominating column height

A single nonzero integral seed gives a finite search bound. Competitors
outside the box have score at least the bound by height domination.
The only score compatibility needed is invariance under canonicalization. -/

set_option autoImplicit false
set_option maxRecDepth 12500
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Analysis.RationalColumnSearch

open_ipra
open RationalColumnHeight (height subst_height)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalOrthogonalBasis (vecZero subst_vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {X Y d H z : PTm n}

def regular (F : PTm 2) (d z : PTm n) :=
  Fm.all (integerRect (var 0) (Syn.shift d) one ⟶
    (value F (var 0) (Syn.shift d) (Syn.shift z) ≐ inst2 F (var 0) (Syn.shift z)) ⋏
    le (height (var 0) (Syn.shift d)) (inst2 F (var 0) (Syn.shift z)))

def minimizes (F : PTm 2) (X d z : PTm n) :=
  Fm.all (integerRect (var 0) (Syn.shift d) one ⟶ neg (vecZero (var 0) (Syn.shift d)) ⟶
    le (inst2 F (Syn.shift X) (Syn.shift z)) (inst2 F (var 0) (Syn.shift z)))

ipra_subst regular [Syn.shift_subst,Syn.subst_shift,subst_integerRect,subst_value,subst_inst2,subst_height]
ipra_subst minimizes [Syn.shift_subst,Syn.subst_shift,subst_integerRect,neg,subst_vecZero,subst_inst2]

theorem regular_at (reg : Γ ⊢[PRAAx] regular F d z)
    (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] (value F X d z ≐ inst2 F X z) ⋏ le (height X d) (inst2 F X z) := by
  ipra_elim reg at X with [ix] using [regular,subst_integerRect,subst_value,subst_inst2,subst_height]

theorem minimizes_at (h : Γ ⊢[PRAAx] minimizes F X d z)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (live : Γ ⊢[PRAAx] neg (vecZero Y d)) :
    Γ ⊢[PRAAx] le (inst2 F X z) (inst2 F Y z) := by
  ipra_elim h at Y with [iy,live] using [minimizes,subst_integerRect,neg,subst_vecZero,subst_inst2]

theorem minimizes_of_cap (reg : Γ ⊢[PRAAx] regular F d z)
    (cap : Γ ⊢[PRAAx] le (inst2 F (best F d H z) z) H) :
    Γ ⊢[PRAAx] minimizes F (best F d H z) d z := by
  unfold minimizes
  ipra_enter [iy,live] with [reg,cap] using
    [subst_regular,subst_integerRect,neg,subst_vecZero,subst_inst2,subst_best]
  have score := regular_at reg iy
  have low := le_congr (.eqRefl _) score.andE₁.eqSymm score.andE₂
  exact le_congr (.eqRefl _) score.andE₁ (best_le F _ cap iy live low)

theorem minimum (reg : Γ ⊢[PRAAx] regular F d z)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (cap : Γ ⊢[PRAAx] le (inst2 F X z) H) :
    let Y := best F d H z
    Γ ⊢[PRAAx] integerRect Y d one ⋏ neg (vecZero Y d) ⋏
      le (inst2 F Y z) H ⋏ minimizes F Y d z := by
  have score := regular_at reg ix
  have b := best_spec F z ix live (le_trans score.andE₂ cap)
    (le_congr score.andE₁.eqSymm (.eqRefl _) cap)
  exact .andI b.andE₁ (.andI b.andE₂.andE₁
    (.andI b.andE₂.andE₂ (minimizes_of_cap reg b.andE₂.andE₂)))

#print axioms regular_at
#print axioms minimizes_at
#print axioms minimizes_of_cap
#print axioms minimum

end LeanProofs.IPRA.Analysis.RationalColumnSearch
