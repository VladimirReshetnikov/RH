import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionCommutation

/-! # Powers and weighted sums of self-adjoint rational matrices

Neither result needs positivity of the metric. A weighted sum also commutes
with any operator commuting with every summand, by
`RationalProjectedEnergy.commute_weighted`. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open RationalCyclicAction (power subst_power power_zero power_succ commute_power)
open RationalGreedySubspaceSelection (selfAdjoint_matSum)
open RationalMatrixAlgebra (matEq_refl)
open RationalMatrixAverages (weighted weighted_at subst_data)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A G m N x : PTm n} {F : PTm 2}

theorem selfAdjoint_power (i : PTm n) (hA : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] selfAdjoint G (power A m i) m := by
  ipra_binduct i using [subst_selfAdjoint, subst_power]
  · ipra_rw [power_zero] using [subst_selfAdjoint]
    exact selfAdjoint_id _ _
  · ipra_step [ih] with [hA] using [subst_selfAdjoint, subst_power]
    ipra_rw [power_succ] using [subst_selfAdjoint]
    exact selfAdjoint_product hA ih (commute_power _ (matEq_refl _ _ _))

/-- Pointwise self-adjointness, with the same parameter order as `preserves`. -/
def selfAdjointFamily (F : PTm 2) (G N m x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    selfAdjoint (Syn.shift G) (inst2 F (var 0) (Syn.shift x)) (Syn.shift m))

ipra_subst selfAdjointFamily [Syn.shift_subst, Syn.subst_shift, subst_selfAdjoint, subst_inst2]

theorem selfAdjointFamily_at {i : PTm n}
    (h : Γ ⊢[PRAAx] selfAdjointFamily F G N m x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] selfAdjoint G (inst2 F i x) m := by
  ipra_elim h at i with [hi] using [selfAdjointFamily, subst_selfAdjoint, subst_inst2]

theorem selfAdjoint_weighted (c : PTm 2) (w : PTm n)
    (h : Γ ⊢[PRAAx] selfAdjointFamily F G N m x) :
    Γ ⊢[PRAAx] selfAdjoint G (weighted c F N w x m) m := by
  unfold weighted
  refine selfAdjoint_matSum _ _ _ _ _ ?_
  ipra_enter [hi] with [h] using [subst_selfAdjointFamily, subst_selfAdjoint, subst_inst2, subst_data]
  ipra_rw [weighted_at c F _ _ _ _] using [subst_selfAdjoint]
  exact selfAdjoint_scale (selfAdjointFamily_at h hi)

#print axioms selfAdjoint_power
#print axioms selfAdjointFamily_at
#print axioms selfAdjoint_weighted

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
