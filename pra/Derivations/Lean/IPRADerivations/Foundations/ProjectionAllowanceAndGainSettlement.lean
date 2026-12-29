import IPRADerivations.Foundations.VolumeDiagramAndHeckeReserve

/-! # Projection allowances, scaled gain settlement, and gain targets

Pure `Foundations/` module (zero `Analysis/`, `AnalyticNumberTheory/`, or `GRH/`
imports) extracting and generalizing to arbitrary arity `n`:
1. `sourceAllowance`, `projection_allowance_with_rounding`, and
   `projection_allowance_cofinal` (`TerminalRateProjectionAllowance`).
2. `settle_scaled_gain`, `clear_loss_factor`, and `settled_cleared_gain`
   (`TerminalSourceTarget.settle` and `TerminalSourceCredit.cleared`).
3. `gainTarget`, `gainTarget_mono_exponent`, `adjust_gainTarget`, and
   `HeightBudget.balance_gainTarget` (`TerminalGainPrice.target`,
   `TerminalCorrectedPrice.adjust`, and `TerminalLocalHeight.Budget.balance`). -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.ProjectionAllowanceAndGainSettlement

open_ipra
open _root_.LeanProofs.IPRA.Foundations.SignedPriceAccounting (zlt zle_cancel_pos_left)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem zlt_zero_of_one_le {w : PTm n} (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] zlt (ZT.ofNat zero) (ZT.ofNat w) := by
  unfold zlt
  ipra_zle sl hw

-- ============================================================================
-- Section 1: Projection allowances (`TerminalRateProjectionAllowance`)
-- ============================================================================

/-- Allowance reserving `20 * f * a * A` units for input form and log rounding. -/
def sourceAllowance (f a A : PTm n) : PTm n := num 20 * f * a * A

/-- The projection and class factor `x^99`, two rounding units, and
`sourceAllowance f (x * b) A` all fit inside `32 * f * (x * b) * A`. -/
theorem projection_allowance_with_rounding (f x b F A : PTm n)
    (hx : Γ ⊢[PRAAx] le two x)
    (hf : Γ ⊢[PRAAx] le one f)
    (x99 : Γ ⊢[PRAAx] le (pw x (num 99)) b)
    (hFA : Γ ⊢[PRAAx] le F A) :
    Γ ⊢[PRAAx] le (sourceAllowance f (x * b) A + F * (pw x (num 99) + two))
      (num 32 * f * (x * b) * A) := by
  have hx1 : Γ ⊢[PRAAx] le one x := le_trans Common.one_le_two hx
  have hb : Γ ⊢[PRAAx] le one b := le_trans (pw_one_le hx1 _) x99
  have count : Γ ⊢[PRAAx] le one (f * x) := Common.one_le_mul _ _ hf hx1
  have cost : Γ ⊢[PRAAx] le (pw x (num 99) + two) (num 3 * f * x * b) := by
    ipra_le sl x99 + 2 * sl hb + 3 * 𝔞 b * sl count
  ipra_le [sourceAllowance] sl (Common.mul_le_mul hFA cost) + 9 * 𝔞 (f * x * b * A)

/-- Cofinal projection allowance `F * x^99 ≤ 32 * f * (x * b) * A`. -/
theorem projection_allowance_cofinal (f x b F A : PTm n)
    (hx : Γ ⊢[PRAAx] le two x)
    (hf : Γ ⊢[PRAAx] le one f)
    (x99 : Γ ⊢[PRAAx] le (pw x (num 99)) b)
    (hFA : Γ ⊢[PRAAx] le F A) :
    Γ ⊢[PRAAx] le (F * pw x (num 99)) (num 32 * f * (x * b) * A) :=
  le_trans (le_trans (mul_le_mul_left F (le_add_right _ two)) (le_add_left _ _))
    (projection_allowance_with_rounding f x b F A hx hf x99 hFA)

-- ============================================================================
-- Section 2: Scaled gain and loss clearing (`TerminalSourceTarget` / `Credit`)
-- ============================================================================

/-- Cancel a common positive scale `J ≥ 1` while substituting a lower bound
`K * y ≤ x` and gain estimate `g ≤ J * y` (`TerminalSourceTarget.settle`). -/
theorem settle_scaled_gain (J K F A V B x y : PTm n) (g b : ZT n)
    (hJ : Γ ⊢[PRAAx] le one J)
    (eq : Γ ⊢[PRAAx] x ≐ K * y)
    (gain : Γ ⊢[PRAAx] zle g (ZT.ofNat J * ZT.ofNat y))
    (pay : Γ ⊢[PRAAx] zle (ZT.ofNat J * b)
      (ZT.ofNat A * (ZT.ofNat F * (ZT.ofNat K * g - ZT.ofNat (J * V)) - ZT.ofNat (J * B)))) :
    Γ ⊢[PRAAx] zle b (ZT.ofNat A * (ZT.ofNat F * (ZT.ofNat x - ZT.ofNat V) - ZT.ofNat B)) := by
  have lower : Γ ⊢[PRAAx] le (K * y) x := le_congr (.eqRefl _) eq.eqSymm (le_refl _)
  apply zle_cancel_pos_left (zlt_zero_of_one_le hJ)
  ipra_zle zsl pay + 𝔞 (A * F * K) * zsl gain + 𝔞 (A * F * J) * sl lower

/-- Cancel a positive loss-clearing factor `F ≥ 1` using `F * U ≤ B`
(`TerminalSourceCredit.cleared`). -/
theorem clear_loss_factor (F S A G U V B : PTm n) (b : ZT n)
    (hF : Γ ⊢[PRAAx] le one F)
    (cost : Γ ⊢[PRAAx] le (F * U) B)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat F * (ZT.ofNat S * b))
      (ZT.ofNat A * (ZT.ofNat F * (ZT.ofNat G - ZT.ofNat V) - ZT.ofNat B))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat S * b)
      (ZT.ofNat A * (ZT.ofNat G - ZT.ofNat V - ZT.ofNat U)) := by
  apply zle_cancel_pos_left (zlt_zero_of_one_le hF)
  ipra_zle zsl h + 𝔞 A * sl cost

/-- Combined one-step settlement canceling both `J ≥ 1` and `F ≥ 1`. -/
theorem settled_cleared_gain (J K F S A G_tot U V B y : PTm n) (g b : ZT n)
    (hJ : Γ ⊢[PRAAx] le one J)
    (hF : Γ ⊢[PRAAx] le one F)
    (eq : Γ ⊢[PRAAx] G_tot ≐ K * y)
    (gain : Γ ⊢[PRAAx] zle g (ZT.ofNat J * ZT.ofNat y))
    (cost : Γ ⊢[PRAAx] le (F * U) B)
    (pay : Γ ⊢[PRAAx] zle (ZT.ofNat J * (ZT.ofNat F * (ZT.ofNat S * b)))
      (ZT.ofNat A * (ZT.ofNat F * (ZT.ofNat K * g - ZT.ofNat (J * V)) - ZT.ofNat (J * B)))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat S * b)
      (ZT.ofNat A * (ZT.ofNat G_tot - ZT.ofNat V - ZT.ofNat U)) :=
  clear_loss_factor F S A G_tot U V B b hF cost
    (settle_scaled_gain J K F A V B G_tot y g (ZT.ofNat F * (ZT.ofNat S * b)) hJ eq gain pay)

-- ============================================================================
-- Section 3: Gain targets and budget balancing
-- ============================================================================

/-- Generalized gain target `F * (S * (v + 1 - b) + (1 + E))` (`TerminalGainPrice.target`). -/
def gainTarget (S F E : PTm n) (v b : ZT n) : ZT n :=
  ZT.ofNat F * (ZT.ofNat S * (v + ZT.ofNat one - b) + ZT.ofNat (one + E))

/-- Monotonicity of `gainTarget` in the exponent `v`. -/
theorem gainTarget_mono_exponent (S F E : PTm n) (v₁ v₂ b : ZT n)
    (hv : Γ ⊢[PRAAx] zle v₁ v₂) :
    Γ ⊢[PRAAx] zle (gainTarget S F E v₁ b) (gainTarget S F E v₂ b) := by
  unfold gainTarget
  ipra_zle 𝔞 (F * S) * zsl hv

/-- Adjust a `gainTarget` from scale `1` and surplus `δ` to scale `S ≥ 1`
after paying a finite correction bound `D * E ≤ S * F * δ`. -/
theorem adjust_gainTarget (S D F : PTm n) (v δ b A E : ZT n)
    (hs : Γ ⊢[PRAAx] le one S)
    (arch : Γ ⊢[PRAAx] zle (gainTarget one F one (v + δ) b) (ZT.ofNat D * A))
    (finite : Γ ⊢[PRAAx] zle (ZT.ofNat D * E) (ZT.ofNat (S * F) * δ)) :
    Γ ⊢[PRAAx] zle (gainTarget S F one v b) (ZT.ofNat D * (ZT.ofNat S * A - E)) := by
  unfold gainTarget at arch ⊢
  ipra_zle 𝔞 S * zsl arch + zsl finite + 𝔞 (two * F) * sl hs

/-- Transfer a scaled `gainTarget` bound from `b.total u` to `b.arch u + b.finite u`. -/
theorem balance_gainTarget (b : HeightBudget n) (M_mul F : PTm n) (u : PTm n) (t R : ZT n)
    (fits : Γ ⊢[PRAAx] b.fits)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat M_mul * gainTarget one F one (b.total u) t) R) :
    Γ ⊢[PRAAx] zle (ZT.ofNat M_mul * gainTarget one F one (b.arch u + b.finite u) t) R := by
  have hmono := gainTarget_mono_exponent one F one (b.arch u + b.finite u) (b.total u) t (b.split u fits)
  ipra_zle zsl h + 𝔞 M_mul * zsl hmono

#print axioms projection_allowance_with_rounding
#print axioms projection_allowance_cofinal
#print axioms settle_scaled_gain
#print axioms clear_loss_factor
#print axioms settled_cleared_gain
#print axioms gainTarget_mono_exponent
#print axioms adjust_gainTarget
#print axioms balance_gainTarget

end LeanProofs.IPRA.Foundations.ProjectionAllowanceAndGainSettlement
