import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussPrefix

/-! Extend a block of polar probes by zero rows. This permits a
test indexed only by the 2f+7 omitted coordinates, with no probe
inputs on any of the remaining d−(2f+7) positions. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem zero_digit (q i : PTm n) : Γ ⊢[PRAAx] digit q zero i ≐ zero :=
  (congrAp2 remF (quo_zero _) (.eqRefl _)).eqTrans (rem_zero _)

theorem both_zero (A q d i : PTm n) : Γ ⊢[PRAAx] both A q d zero i ≐ zero := by
  refine Prf.eqTrans (congrAdd ?_ ?_) (zero_add zero)
  · apply sum_zero_of_bounded
    ipra_enter [_hj] using [subst_rowData]
    ipra_rw [coefficient_at,zero_digit,mul_zero]
  · apply sum_zero_of_bounded
    ipra_enter [_hj] using [subst_rowData]
    ipra_rw [transposed_at,zero_digit,mul_zero]

theorem field_zero (T : PTm 2) (q d f b x j : PTm n) :
    Γ ⊢[PRAAx] field T q d f b zero x j ≐ zero := by
  apply sum_zero_of_bounded
  ipra_enter [_hℓ] using [subst_bundle]
  ipra_rw [field_at]
  unfold component
  ipra_rw [both_zero,mul_zero]

def extend (A : System) (V : PTm 2) : PTm 2 :=
  sg (monus (width (inst1 A.f (var 1))) (var 0))*inst2 V (var 0) (var 1)

theorem extend_at (A : System) (V : PTm 2) (i x : PTm n) :
    inst2 (extend A V) i x = sg (monus (width (inst1 A.f x)) i)*inst2 V i x := by
  change Syn.subst ![i,x] (extend A V) = _
  simp only [extend,PTm.subst_mul,PTm.subst_monus,sg,PTm.subst_zero,PTm.subst_succ,subst_width,subst_inst1,subst_inst2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem early (A : System) (V : PTm 2) (i x : PTm n)
    (h : Γ ⊢[PRAAx] lt i (width (inst1 A.f x))) :
    Γ ⊢[PRAAx] inst2 (extend A V) i x ≐ inst2 V i x := by
  rw [extend_at]
  exact (congrMul (Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ h))
    (.eqRefl _)).eqTrans (one_mul _)

theorem late (A : System) (V : PTm 2) (i x : PTm n)
    (h : Γ ⊢[PRAAx] le (width (inst1 A.f x)) i) :
    Γ ⊢[PRAAx] inst2 (extend A V) i x ≐ zero := by
  rw [extend_at]
  have z : Γ ⊢[PRAAx] monus (width (inst1 A.f x)) i ≐ zero := h
  exact (congrMul ((congrMonus (.eqRefl _) (congrMonus (.eqRefl _) z)).eqTrans
    sg_zero) (.eqRefl _)).eqTrans (zero_mul _)

#print axioms field_zero
#print axioms late

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
