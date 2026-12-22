import IPRADerivations.Foundations.QuadraticSmoothing
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Real.RealCharDivisorBounds
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-!
# Square contributions to the smoothed real character divisor sum

A bounded change of index collects the positive-square terms of an arbitrary natural weight.
The real character divisor-count bounds then give the smoothed square mass as a lower bound
for the actual signed convolution.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_up_shift')
open LeanProofs.IPRA.Foundations.QuadraticSmoothing (guarded_square_cmp zle_cmp_congr)

export LeanProofs.IPRA.Foundations.PositiveSquareSum
  (positiveSquareBody squareValues inst_square_values positive_square_sum)
export LeanProofs.IPRA.Foundations.QuadraticSmoothing
  (smoothingWeightBody smoothing_weight_at smoothedDivisorBody smoothed_divisor_at)

variable {k : Nat} {Γ : List (Fm PTm k)}

private abbrev square (n : PTm k) : PTm k := n * n

private theorem shift_smoothed_positive_law {χp χm : PTm 2} {q t : PTm k}
    (h : Γ ⊢[PRAAx] realCharMulP χp χm q t) :
    Γ.map Fm.shift ⊢[PRAAx] realCharMulP χp χm (Syn.shift q) (Syn.shift t) := by
  have h' := h.shift
  simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, rem, subst_ap2,
    PTm.subst_mul, PTm.subst_add, subst_up_shift', Syn.subst_var, Syn.up_one, Syn.up_zero, Syn.shift_var] at h'
  exact h'

private theorem shift_smoothed_negative_law {χp χm : PTm 2} {q t : PTm k}
    (h : Γ ⊢[PRAAx] realCharMulM χp χm q t) :
    Γ.map Fm.shift ⊢[PRAAx] realCharMulM χp χm (Syn.shift q) (Syn.shift t) := by
  have h' := h.shift
  simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, rem, subst_ap2,
    PTm.subst_mul, PTm.subst_add, subst_up_shift', Syn.subst_var, Syn.up_one, Syn.up_zero, Syn.shift_var] at h'
  exact h'

/-- The square contributions bound the actual signed smoothed divisor sum from below. -/
theorem real_char_smoothed_square_mass (χp χm : PTm 2) {q t : PTm k}
    (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] realCharMulP χp χm q t)
    (hm : Γ ⊢[PRAAx] realCharMulM χp χm q t)
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (h1P : Γ ⊢[PRAAx] inst2 χp (rem one q) t ≐ one)
    (h1M : Γ ⊢[PRAAx] inst2 χm (rem one q) t ≐ zero)
    (N : PTm k) :
    let z := pairT (square N) (pairT q t)
    Γ ⊢[PRAAx] zle
      (ZT.ofNat (ap2 (sumF (squareValues smoothingWeightBody)) N z))
      ((smoothedDivisorBody (realCharDivisorBody χp χm)).sum (succ (square N)) z) := by
  let X := square N
  let z := pairT X (pairT q t)
  let b := realCharDivisorBody χp χm
  let f := ZB.ofNat (positiveSquareBody smoothingWeightBody)
  have he : ZT.toZ Γ (ZT.ofNat (ap2 (sumF (squareValues smoothingWeightBody)) N z)) =
      ZT.toZ Γ (f.sum (succ X) z) := by
    rw [ZT.toZ_ofNat, ZB.toZ_sum_ofNat, natEq (positive_square_sum (Γ := Γ) smoothingWeightBody N z)]
  refine zle_cmp_congr he rfl (ZB.sum_zle f (smoothedDivisorBody b) z (succ X) (.allI (.impI ?_)))
  simp only [z, shift_pairT]
  have hQ := Order.shift_one_le hq
  have hp' := shift_smoothed_positive_law hp
  have hm' := shift_smoothed_negative_law hm
  have hb' : Γ.map Fm.shift ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
      le (inst2 χp (var 0) (Syn.shift (Syn.shift t)) + inst2 χm (var 0) (Syn.shift (Syn.shift t))) one) := by
    have h' := hb.shift
    simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_le, subst_inst2, PTm.subst_add,
      subst_up_shift', Syn.subst_var, Syn.up_zero, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] at h'
    exact h'
  have hoP : Γ.map Fm.shift ⊢[PRAAx] inst2 χp (rem one (Syn.shift q)) (Syn.shift t) ≐ one := by
    simpa [Syn.shift] using Order.shift_eq h1P
  have hoM : Γ.map Fm.shift ⊢[PRAAx] inst2 χm (rem one (Syn.shift q)) (Syn.shift t) ≐ zero := by
    simpa [Syn.shift] using Order.shift_eq h1M
  refine guarded_square_cmp b (var 0) _ _ (.impI ?_) (.impI ?_)
  · exact (real_char_divisor_bounds χp χm hQ.wk.wk hp'.wk.wk hm'.wk.wk hb'.wk.wk hoP.wk.wk hoM.wk.wk
      Prf.hyp0).andE₁
  · exact (real_char_divisor_bounds χp χm hQ.wk.wk hp'.wk.wk hm'.wk.wk hb'.wk.wk hoP.wk.wk hoM.wk.wk
      Prf.hyp0).andE₂

#print axioms real_char_smoothed_square_mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
