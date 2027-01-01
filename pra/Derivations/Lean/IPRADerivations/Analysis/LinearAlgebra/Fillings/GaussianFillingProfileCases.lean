import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBlockRows
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingProfileBlocks
import IPRADerivations.Foundations.ThreeBlocks

/-! # Realizing three consecutive blocks of prescribed row lengths

Use a common rectangle for every group. Transpose the selected
row profile within that rectangle and keep all columns, including
those of height zero. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBlocks

open_ipra
open LeanProofs.IPRA.Foundations.ThreeBlocks (body data subst_data first middle last)
open LeanProofs.IPRA.Combinatorics.Occupancy (decreasing subst_decreasing)
open GaussianFillingAction (profileBlock)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M W N a b c x : PTm n} {f g h : PTm 2}

def fits (f : PTm 2) (N W x : PTm n) :=
  decreasing f N x ⋏ Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (inst2 f (var 0) (Syn.shift x)) (Syn.shift W))

ipra_subst fits [subst_decreasing,subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem three_profiles (R : PTm n) (split : Γ ⊢[PRAAx] M ≐ a+b+c)
    (hf : Γ ⊢[PRAAx] fits f N W x) (hg : Γ ⊢[PRAAx] fits g N W x)
    (hh : Γ ⊢[PRAAx] fits h N W x) :
    let D := diagram (body f g h) M W N R (data a b x)
    Γ ⊢[PRAAx] profileBlock tag D (M*W) N W zero a f x ⋏
      profileBlock tag D (M*W) N W a b g x ⋏ profileBlock tag D (M*W) N W (a+b) c h x := by
  dsimp only
  refine .andI ?_ (.andI ?_ ?_)
  · unfold profileBlock
    ipra_enter [hj] with [split,hf] using [subst_diagram,subst_data,subst_fits]
    ipra_scope j sh Δ shifting [a,M]
    have lo : Δ ⊢[PRAAx] lt (zero+j) a' := lt_congr (zero_add _).eqSymm (.eqRefl _) hj
    have inside : Δ ⊢[PRAAx] lt (zero+j) M' :=
      lt_congr (.eqRefl _) split.eqSymm
        (lt_of_lt_of_le lo (le_trans (le_add_right _ _) (le_add_right _ _)))
    refine profile_of_eq inside hf.andE₁ hf.andE₂ ?_
    ipra_enter [_hi] with [lo] using [subst_inst2,subst_data]
    exact first _ _ _ _ _ _ lo
  · unfold profileBlock
    ipra_enter [hj] with [split,hg] using [subst_diagram,subst_data,subst_fits]
    ipra_scope j sh Δ shifting [a,b,M]
    have hi : Δ ⊢[PRAAx] lt (a'+j) (a'+b') := le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left _ hj)
    have inside : Δ ⊢[PRAAx] lt (a'+j) M' :=
      lt_congr (.eqRefl _) split.eqSymm (lt_of_lt_of_le hi (le_add_right _ _))
    refine profile_of_eq inside hg.andE₁ hg.andE₂ ?_
    ipra_enter [_hi] with [hi] using [subst_inst2,subst_data]
    exact middle _ _ _ _ _ (le_add_right _ _) hi
  · unfold profileBlock
    ipra_enter [hj] with [split,hh] using [subst_diagram,subst_data,subst_fits]
    ipra_scope j sh Δ shifting [a,b,M]
    have inside : Δ ⊢[PRAAx] lt (a'+b'+j) M' :=
      lt_congr (.eqRefl _) split.eqSymm (le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left _ hj))
    refine profile_of_eq inside hh.andE₁ hh.andE₂ ?_
    ipra_enter [_hi] using [subst_inst2,subst_data]
    exact last _ _ _ _ _ (le_add_right _ _)

#print axioms subst_fits
#print axioms three_profiles

end LeanProofs.IPRA.Analysis.GaussianFillingBlocks
