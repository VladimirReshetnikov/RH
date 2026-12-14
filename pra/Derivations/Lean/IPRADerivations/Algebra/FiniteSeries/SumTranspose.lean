import IPRADerivations.Algebra.FiniteSeries.SumLinear

/-! # Transpose an array supplied by a single summand program -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def transposeBody (f : PTm 2) : PTm 2 :=
  inst2 f (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

omit [Coefficients] in
theorem transpose_at (f : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (transposeBody f) i (pairT j x) ≐ inst2 f j (pairT i x) := by
  ipra_eval [transposeBody,subst_inst2]
  refine congrInst2 f (fst_pair _ _) ?_
  ipra_rw [snd_pair] using [subst_pairT]

theorem nested_transpose (f : PTm 2) (q F N m k x : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] nestedSum f q F N m k x ≐ nestedSum (transposeBody f) q F N k m x := by
  refine nested_sum_exchange _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [_hi,_hj]
  exact (transpose_at _ _ _ _).eqSymm

#print axioms transpose_at
#print axioms nested_transpose

end LeanProofs.IPRA.Algebra.FiniteSeries
