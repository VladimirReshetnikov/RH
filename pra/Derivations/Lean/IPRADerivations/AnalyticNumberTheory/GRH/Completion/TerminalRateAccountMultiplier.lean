import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountHadamard

/-! Charge a multiplier directly at the library radius. The radius comparison uses one cleared inequality for all labels. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalMetric (comparison_to_cleared)
open GaussianRationalSyntheticBounds (natCode_represents)
open GaussianRootSchedule (binaryLength)
open RationalIntegerNormalization (normalize_preserves_value)
open TerminalGeneratorMultiplier (caps)
open TerminalGeneratorProjection (source)
open TerminalGeneratorMixed (subst_targets)
open TerminalRateBudget (scale scale_positive raw)
open TerminalRateCeiling (top bottom paid)

variable {Γ : List (Fm PTm 1)}

section
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem multiplier_of_source (A m T B P U V : PTm n)
    (h : Γ ⊢[PRAAx] source A m T B P) (hv : Γ ⊢[PRAAx] le one V)
    (hB : Γ ⊢[PRAAx] le (B*V) (U*one)) :
    Γ ⊢[PRAAx] caps P m U V := by
  unfold caps
  ipra_enter [hi] with [hv,hB]
  have e := h.andE₂.andE₁.allOpen.wk.impE hi
  simp only [Syn.shift,subst_targets] at e
  exact bounded_radius_mono _ _ _ _ _ (le_refl _) hv hB e

end

theorem multiplier (A m T B P D k : PTm 1) (hd : Γ ⊢[PRAAx] le one D)
    (a : ZT 1) (h : Γ ⊢[PRAAx] zle (ZT.ofNat (D*binaryLength B)) a)
    (e : Γ ⊢[PRAAx] source A m T B P) :
    Γ ⊢[PRAAx] caps P m (top (scale D k) (raw k a)) (bottom (scale D k) (raw k a)) := by
  have hv := (paid _ (raw k a) (scale_positive D k hd)).andE₁.andE₂
  have c := comparison_to_cleared _ _ _ _ _ _ (natCode_represents _)
    (normalize_preserves_value _ _ hv) (cover D k B hd a h)
  exact multiplier_of_source _ _ _ _ _ _ _ e hv (le_congr (mul_comm _ _) (.eqRefl _) c)

#print axioms multiplier_of_source
#print axioms multiplier

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
