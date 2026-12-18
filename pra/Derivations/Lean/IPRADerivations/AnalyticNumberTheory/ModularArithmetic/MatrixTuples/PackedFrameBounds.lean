import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFramePrefix
import IPRADerivations.Combinatorics.FiniteRetraction
import IPRADerivations.Foundations.FilteredEnumerationCode

/-! # A split frame has at most as many columns as rows

Multiplication by the matrix and its left inverse gives a retraction
on the intervals of vector words, including zero-dimensional spaces. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds size_le)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sel sel_spec)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (subst_sel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t l M L k d T B : PTm n}

private def into : PTm 2 := inst2 leftProduct (var 0) (fstT (var 1))
private def back : PTm 2 := inst2 leftProduct (var 0) (sndT (var 1))

private theorem into_at (p t l M x u : PTm n) :
    Γ ⊢[PRAAx] inst2 into u (pairT (dims p t l one M) x) ≐ mul p t l one M u := by
  unfold dims
  ipra_eval [into,subst_inst2,leftProduct,subst_mul]

private theorem back_at (p t l L x u : PTm n) :
    Γ ⊢[PRAAx] inst2 back u (pairT x (dims p l t one L)) ≐ mul p l t one L u := by
  unfold dims
  ipra_eval [back,subst_inst2,leftProduct,subst_mul]

theorem width_le_height (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] mul p l t l L M ≐ unit p l) : Γ ⊢[PRAAx] le l t := by
  have h := le_trans Common.one_le_two hp
  have e : Γ ⊢[PRAAx] embeds into back (size p l one) (size p t one)
      (pairT (dims p t l one M) (dims p l t one L)) := by
    unfold embeds
    ipra_enter [hu] with [hp,hl,h] using [subst_size,subst_dims,subst_mul,subst_unit]
    exact .andI (lt_congr (into_at _ _ _ _ _ _).eqSymm (.eqRefl _) (mul_lt _ _ _ _ _ h))
      ((back_at _ _ _ _ _ _).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) (into_at _ _ _ _ _ _)).eqTrans
        (frame_recovers hp hl hu)))
  have a := le_congr (Common.pw_one _) (Common.pw_one _) (size_le e)
  ipra_cases (lt_or_le t l) as [small,ok] with [hp,h,a]
  · refine lt_irrefl _ _ (lt_of_lt_of_le ?_ (le_trans (pw_le_pw_exp h small) a))
    exact lt_congr (Common.mul_one_right _) (pw_succ _ _).eqSymm
      (Order.mul_lt_mul_left (pw_one_le h _) hp)
  exact ok

def chosenFrame (p t d k T B : PTm n) :=
  sel frameBody zero (size p t (d*k)) (frameData p t d k T B)

ipra_subst chosenFrame [subst_sel,subst_size,subst_frameData]

theorem chosenFrame_spec (hc : Γ ⊢[PRAAx] le one (frameCount p t d k T B)) :
    let M := chosenFrame p t d k T B
    Γ ⊢[PRAAx] lt M (size p t (d*k)) ⋏ neg (inst2 frameBody M (frameData p t d k T B) ≐ zero) := by
  have a := sel_spec frameBody (r := zero) hc
  exact .andI a.andE₁ a.andE₂.andE₁

theorem frame_width (hp : Γ ⊢[PRAAx] le two p) (hc : Γ ⊢[PRAAx] le one (frameCount p t d k T B)) :
    Γ ⊢[PRAAx] le (d*k) t :=
  width_le_height hp (frameInverse_spec (of_frameBody (chosenFrame_spec hc).andE₂).andE₂).andE₂

theorem frameCount_too_wide (T B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] lt t (d*k)) : Γ ⊢[PRAAx] frameCount p t d k T B ≐ zero := by
  ipra_cases (lt_or_le zero (frameCount p t d k T B)) as [hc,hz] with [hp,h]
  · exact lt_irrefl _ _ (lt_of_lt_of_le h (frame_width hp hc))
  exact le_antisymm hz (zero_le _)

#print axioms width_le_height
#print axioms frameCount_too_wide

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
