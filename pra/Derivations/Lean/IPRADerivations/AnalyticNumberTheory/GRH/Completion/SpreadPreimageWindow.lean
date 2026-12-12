import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNearIsometry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedCode

/-! Pay every translated window of the actual selection program
using the near-isometry estimate at the identity. The signed data
and both scales are computed from the raw translation table. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 4500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAmbientPreimage

open_ipra
open SpreadGreedyStack (fields score)
open SpreadRestrictedTranslate (input params restricted subst_input)
open SpreadTranslatedUnitary (action subst_action)
open SpreadTranslatedArray (coordinates cost subst_cost funded block)
open SpreadStackProjector (coefficients scale paid projection tableAt)
open SpreadProjectorGram (window near subst_inputs inputs segment columns)
open SpreadProjectionPairing (orthogonal of_frame)
open SpreadPivotCoordinates (frame_shape frame_rank)
open SpreadTranslateStack (shape_stack)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem stack_orthogonal (T : PTm 3) (h v s y : PTm n) :
    Γ ⊢[PRAAx] orthogonal (tableAt T h v s y) v :=
  of_frame _ _ _ (frame_shape _ _ _) (frame_rank _ _ _ (shape_stack T h v s y))

variable (T : PTm 3) (p inv U : PTm 2) (a v c z f x h A H : PTm n)
  (hv : Γ ⊢[PRAAx] le one v) (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
  (e : Γ ⊢[PRAAx] action T p inv U (succ (fstT (input a v c z f x))) v (c*pw (succ z) f) (input a v c z f x))
  (iso : Γ ⊢[PRAAx] first T v (c*pw (succ z) f) (input a v c z f x) A H)

include hv hc hz e iso

theorem at_translate (g : PTm n) (hg : Γ ⊢[PRAAx] lt g (succ (fstT (input a v c z f x)))) :
    let y := input a v c z f x
    let d := c*pw (succ z) f
    let G := succ (fstT y)
    let V := restricted T
    let R := cost T G v d y
    let D := inst2 (scale V) h y
    let B := R*R*H
    Γ ⊢[PRAAx] zle (ZT.ofNat (D*(A*B*inst2 (score V) g (pairT h y))))
      (window (coefficients V) (coordinates T) v (G*d) g d (pairT h y) + ZT.ofNat (D*(d*B))) := by
  intro y d G V R D B
  have data := fields (Γ := Γ) a d v (c*pw z f) (params c z f x)
  have tv := data.andE₂.andE₂.andE₁
  have ts := data.andE₂.andE₂.andE₂
  have pr := projection V h v _ (G*d) y tv ts
  have tr := block T G v d y (.eqRefl _) tv data.andE₂.andE₁ h g hg
  have pos := (paid V h v _ (G*d) y tv ts hv).andE₁
  have hf := shape_rank T a v c z f x h g hc hz
  ipra_rw [score_at T a v c z f x h g]
  exact SpreadRealTrace.window_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pr tr hv pos (funded _ _ _ _ _)
    (stack_orthogonal _ _ _ _ _) (of_frame _ _ _ hf.andE₁ hf.andE₂)
    (fixed_matrix T a v c z f x h g hc hz) (on_preimage T p inv U a v c z f x h g _ A H hc hz hg e iso)

theorem all_windows :
    let y := input a v c z f x
    let d := c*pw (succ z) f
    let G := succ (fstT y)
    let V := restricted T
    let R := cost T G v d y
    Γ ⊢[PRAAx] near (coefficients V) (coordinates T) (score V) v G d A (R*R*H)
      (inst2 (scale V) h y) (pairT h y) := by
  dsimp only
  unfold near
  ipra_enter [hg] with [hv,hc,hz,e,iso] using [subst_action,subst_input,subst_first,subst_cost,pw]
  exact at_translate T p inv U _ _ _ _ _ _ (Syn.shift h) _ _ hv hc hz e iso _ hg

#print axioms all_windows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAmbientPreimage
