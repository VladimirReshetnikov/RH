import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.FiniteFTC
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.SubstCommand
import IPRADerivations.Foundations.NaturalDistance

/-! # Variation under a one-step choice within each row

When every new entry copies its old value or its right neighbor and the
last entry stays fixed, the variation pays for the move at the left end. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations.NaturalDistance

variable {n : ℕ} {Γ : List (Fm PTm n)}

def V (f : PTm 2) (d y : PTm n) := ap2 (sumF (adB f (shiftBody f))) d y

ipra_subst V [subst_ap2]

theorem coincide {a b : PTm n} (e : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] absd a b ≐ zero :=
  (absd_congr e (.eqRefl _)).eqTrans
    ((congrAdd (monus_self b) (monus_self b)).eqTrans (zero_add _))

private theorem cell (a b c z : PTm n) (h : Γ ⊢[PRAAx] (b ≐ a) ⋎ (b ≐ c)) :
    Γ ⊢[PRAAx] le (absd a b + absd b z) (absd c z + absd a c) := by
  ipra_rcases h as left | right
  · refine le_congr ?_ (add_comm _ _) (absd_triangle a c z)
    exact ((congrAdd (coincide left.eqSymm) (absd_congr left (.eqRefl z))).eqTrans
      (zero_add _)).eqSymm
  exact le_congr (congrAdd (absd_congr (.eqRefl a) right) (absd_congr right (.eqRefl z))).eqSymm
    (add_comm _ _) (le_refl _)

theorem decrease (f g : PTm 2) (d y : PTm n)
    (endpt : Γ ⊢[PRAAx] inst2 f d y ≐ inst2 g d y)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      ((inst2 g (var 0) (Syn.shift y) ≐ inst2 f (var 0) (Syn.shift y)) ⋎
        (inst2 g (var 0) (Syn.shift y) ≐ inst2 f (succ (var 0)) (Syn.shift y))))) :
    Γ ⊢[PRAAx] le (absd (inst2 f zero y) (inst2 g zero y) + V g d y) (V f d y) := by
  have h := FiniteFTC.ftc_lower (Γ := Γ) (adB f g) (adB g (shiftBody g))
    (adB f (shiftBody f)) y d zero (.allImpI (by
      simp only [inst2_adB,inst2_shiftBody]
      exact le_trans (cell _ _ _ _ rows.allImpOpen) (le_add_right _ _)))
  simp only [FiniteFTC.DnInv,inst2_adB] at h
  exact le_congr (.eqRefl _) ((add_eq_of_right_zero (mul_zero d)).eqTrans
    (add_eq_of_left_zero (coincide endpt))) h

theorem decrease_of_step (f g : PTm 2) (d y : PTm n)
    (endpt : Γ ⊢[PRAAx] inst2 f d y ≐ inst2 g d y)
    (step : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (σ : Fin n → PTm m) (j : PTm m),
      (∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) → (Δ ⊢[PRAAx] φ.subst σ)) →
      (Δ ⊢[PRAAx] lt j (Syn.subst σ d)) →
      (Δ ⊢[PRAAx] (inst2 g j (Syn.subst σ y) ≐ inst2 f j (Syn.subst σ y)) ⋎
        (inst2 g j (Syn.subst σ y) ≐ inst2 f (succ j) (Syn.subst σ y)))) :
    Γ ⊢[PRAAx] le (absd (inst2 f zero y) (inst2 g zero y) + V g d y) (V f d y) := by
  refine decrease f g d y endpt (.allImpI ?_)
  exact step (fun i => var i.succ) (var 0) (fun h => h.shift.wk) Prf.hyp0

#print axioms coincide
#print axioms decrease
#print axioms decrease_of_step

end LeanProofs.IPRA.Analysis.RowVariation
