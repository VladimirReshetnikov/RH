import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSampleFibers
import IPRADerivations.Analysis.Inequalities.Weighted.WeightedCauchySchwarz

/-! Cauchy–Schwarz in the class fibers, with the common denominator
cleared. For each fiber the two factors are its automorphism order
times the square of its size, and its reciprocal-order weight. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis.WeightedCauchySchwarz (weighted_cs inst2_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D N x : PTm n}

theorem constant_factor (f b : PTm 2)
    (u : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 b (var 0) (Syn.shift x) ≐ Syn.shift D)) :
    Γ ⊢[PRAAx] ap2 (sumF (f*b)) N x ≐ ap2 (sumF f) N x * D := by
  ipra_sum_lin on N [hi]
  exact congrMul (.eqRefl _) (u.allOpen.wk.impE hi)

theorem fiber_moment (f a w b : PTm 2)
    (d : Γ ⊢[PRAAx] le one D)
    (u : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 b (var 0) (Syn.shift x) ≐ Syn.shift D))
    (v : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 w (var 0) (Syn.shift x) * inst2 a (var 0) (Syn.shift x) ≐ Syn.shift D)) :
    let F := ap2 (sumF f) N x
    Γ ⊢[PRAAx] le (F*F*D) (ap2 (sumF w) N x * ap2 (sumF (a*(f*f))) N x) := by
  intro F
  have r : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 b (var 0) (Syn.shift x) * inst2 b (var 0) (Syn.shift x))
        (inst2 a (var 0) (Syn.shift x) * inst2 (w*b) (var 0) (Syn.shift x))) := by
    ipra_enter [hi]
    rw [inst2_mul]
    have h := u.allOpen.wk.impE hi
    have k := v.allOpen.wk.impE hi
    simp only [Syn.shift] at k h
    exact le_congr (.eqRefl _) (by ipra_ring)
      (le_congr (congrMul (k.eqTrans h.eqSymm) (.eqRefl _)) (.eqRefl _) (le_refl _))
  have z := weighted_cs (a := f) (b := b) (w := a) (c := w*b) r
  have t := constant_factor f b u
  have y := constant_factor w b u
  have g := le_congr (congrMul t t) (congrMul (.eqRefl _) y) z
  exact mul_le_cancel_at (Common.pos_of_one_le d) (le_congr (by ipra_ring) (by ipra_ring) g)

#print axioms constant_factor
#print axioms fiber_moment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
