import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCopiesHead
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameLeading
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameBounds

/-! # Invariance of the leading test under a change within each block

The full product and its initial block of columns undergo invertible
changes on the right. Both zero tests therefore survive the change,
independently of the depth or any minimality hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t m s d k Y K R J T B i : PTm n}

theorem eqb_zero_basis (hp : Γ ⊢[PRAAx] le two p)
    (basis : Γ ⊢[PRAAx] basisChange p t K R) (hy : Γ ⊢[PRAAx] lt Y (size p m t)) :
    Γ ⊢[PRAAx] eqb (mul p m t t Y K) zero ≐ eqb Y zero := by
  have h := le_trans Common.one_le_two hp
  exact (Common.congrEqb (.eqRefl _) (zero_mul_matrix m t t K h).eqSymm).eqTrans
    (eqb_mul_right hp (basisChange_reverse hp basis) hy (zero_lt _ _ h))

theorem eqb_scaled_basis (δ : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (basis : Γ ⊢[PRAAx] basisChange p t K R) (hy : Γ ⊢[PRAAx] lt Y (size p m t)) :
    Γ ⊢[PRAAx] eqb (δ*mul p m t t Y K) zero ≐ eqb (δ*Y) zero := by
  refine Permutation.eqb_swap (.impI (.impI (Prf.hyp1.impE ?_))) (.impI ?_)
  · refine .orE (zero_or_zero_of_mul Prf.hyp0) (mul_eq_zero_of_left .hyp0) ?_
    exact mul_eq_zero_of_right ((mul_eq _ _ _ _ .hyp0 (.eqRefl _)).eqTrans
      (zero_mul_matrix _ _ _ _ (le_trans Common.one_le_two hp.wk.wk.wk)))
  exact .orE (zero_or_zero_of_mul Prf.hyp0) (mul_eq_zero_of_left .hyp0)
    (mul_eq_zero_of_right (zero_of_mul_basis hp.wk.wk basis.wk.wk hy.wk.wk .hyp0))

theorem inverse_intertwines (hp : Γ ⊢[PRAAx] le two p)
    (ht : Γ ⊢[PRAAx] lt T (size p t t)) (basis : Γ ⊢[PRAAx] basisChange p t K R)
    (e : Γ ⊢[PRAAx] mul p t t t T K ≐ mul p t t t K B) :
    Γ ⊢[PRAAx] mul p t t t B R ≐ mul p t t t R T :=
  factor_intertwines hp basis.andE₂.andE₂ e
    ((mul_unit hp ht).eqTrans (unit_mul hp ht).eqSymm) (basisChange_reverse hp basis)

namespace FrameImages

theorem representative_width (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i (count p (d*s) d k T B)) : Γ ⊢[PRAAx] le k s :=
  Common.mul_cancel_le hd (width_le_height hp
    (frameInverse_spec (of_frameBody (representative_spec hi).andE₁.andE₂).andE₂).andE₂)

theorem leadingBit_copies (δ : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le k s)
    (full : Γ ⊢[PRAAx] basisChange p (d*s) (copies p d s K) R)
    (first : Γ ⊢[PRAAx] basisChange p (d*k) (copies p d k K) J)
    (hy : Γ ⊢[PRAAx] lt Y (size p m (d*s))) :
    Γ ⊢[PRAAx] leadingBit p m d k s δ (mul p m (d*s) (d*s) Y (copies p d s K)) ≐
      leadingBit p m d k s δ Y :=
  congrMul (eqb_scaled_basis δ hp full hy)
    ((Common.congrEqb (mul_copies_headIn m Y K hp hd hk) (.eqRefl _)).eqTrans
      (eqb_zero_basis hp first (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hp))))

#print axioms eqb_zero_basis
#print axioms eqb_scaled_basis
#print axioms inverse_intertwines
#print axioms representative_width
#print axioms leadingBit_copies

end FrameImages
end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
