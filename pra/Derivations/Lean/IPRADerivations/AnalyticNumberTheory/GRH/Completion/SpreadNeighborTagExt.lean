import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborVectorExt

/-! Changing the address of a row while preserving all its entries
preserves both parts of its radix profile and its complete tag. -/

set_option autoImplicit false
set_option maxHeartbeats 270000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborVectorExt

open_ipra
open SpreadNeighborDigits (low high low_at high_at skip subst_low subst_high)
open SpreadNeighborNormalize (norm data subst_data norm_at inverse subst_inverse)
open SpreadNeighborPivot (index)
open SpreadNeighborTag (tag light heavy reduced)
open SpreadNeighborProfile (simple lifted subst_simple subst_lifted)
open SpreadNeighborLabels (torsion primitive subst_torsion subst_primitive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {v : PTm 2} {x y : PTm n}

theorem low_eq (p j : PTm n) (h : Γ ⊢[PRAAx] agrees v x y) :
    Γ ⊢[PRAAx] low v p j x ≐ low v p j y := by
  apply digits
  ipra_enter with [h] using [subst_agrees]
  ipra_rw [low_at,low_at,read (var 0) h]

theorem high_eq (p i j : PTm n) (h : Γ ⊢[PRAAx] agrees v x y) :
    Γ ⊢[PRAAx] high v p i j x ≐ high v p i j y := by
  apply digits
  ipra_enter with [h] using [subst_agrees]
  ipra_rw [high_at,high_at,read (skip (Syn.shift j) (var 0)) h]

theorem normalized (b j : PTm n) (h : Γ ⊢[PRAAx] agrees v x y) :
    Γ ⊢[PRAAx] agrees (norm v) (data v b j x) (data v b j y) := by
  ipra_enter with [h] using [subst_agrees,subst_data]
  ipra_rw [norm_at,norm_at]
  change _ ⊢[PRAAx] rem (inverse _ _ * _) _ ≐ rem (inverse _ _ * _) _
  ipra_rw [read (Syn.shift j) h,read (var 0) h] using [subst_inverse]

theorem light_eq (p i : PTm n) (h : Γ ⊢[PRAAx] agrees v x y) :
    Γ ⊢[PRAAx] light v p i x ≐ light v p i y := by
  unfold light simple
  ipra_rw [index_eq p i h,low_eq p _ (normalized p (index v p i y) h)]
    using [subst_torsion,subst_low,subst_data]

theorem heavy_eq (p i : PTm n) (h : Γ ⊢[PRAAx] agrees v x y) :
    Γ ⊢[PRAAx] heavy v p i x ≐ heavy v p i y := by
  have g := normalized (p*p) (index v p i y) h
  unfold heavy lifted
  ipra_rw [index_eq p i h,low_eq p _ g,high_eq p i _ g]
    using [subst_primitive,subst_low,subst_high,subst_data]

theorem tag_eq (p i : PTm n) (h : Γ ⊢[PRAAx] agrees v x y) :
    Γ ⊢[PRAAx] tag v p i x ≐ tag v p i y :=
  choose_eq p i h (heavy_eq p i h)
    (choose_eq p i (divided p h) (light_eq p i (divided p h)) (.eqRefl _))

#print axioms tag_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborVectorExt
