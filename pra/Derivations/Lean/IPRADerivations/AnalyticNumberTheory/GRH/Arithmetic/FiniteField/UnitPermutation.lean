import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.UnitIndices

/-! Reindex the sum of the distances by right multiplication.
The return equations for the two index maps come from the
last power before the first positive return. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lengths : PTm 2 :=
  let z := var 1
  distance (fstT z) (fstT (sndT z)) (fstT (sndT (sndT z)))
    (sndT (sndT (sndT z))) (succ (var 0))

theorem lengths_at (p d H a i : PTm n) :
    Γ ⊢[PRAAx] inst2 lengths i (args p d H a) ≐ distance p d H a (succ i) := by
  unfold args
  ipra_eval [lengths,subst_distance]

variable {p d H a : PTm n}

theorem sum_eq (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a) :
    let z := args p d H a
    Γ ⊢[PRAAx] ap2 (sumF (Permutation.FS lengths forward)) (size p d) z ≐
      ap2 (sumF lengths) (size p d) z := by
  refine Totatives.sum_perm (τ := backward) ?_ ?_ ?_
  · unfold Permutation.rangeAll
    ipra_enter [] with [h] using [subst_valid,subst_size,subst_args]
    exact lt_congr (forward_at _ _ _ _ _).eqSymm (.eqRefl _) (action_bound h _ _)
  · unfold Permutation.invAll
    ipra_enter [hi] with [h,ha] using [subst_valid,subst_member,subst_size,subst_args]
    refine .andI (lt_congr (backward_at _ _ _ _ _).eqSymm (.eqRefl _) (action_bound h _ _)) ?_
    ipra_rw [forward_at,backward_at] using [subst_act]
    exact act_act h (back_mem h ha) ha (back_mul h ha) hi
  · unfold Permutation.retAll
    ipra_enter [hi] with [h,ha] using [subst_valid,subst_member,subst_size,subst_args]
    ipra_rw [backward_at,forward_at] using [subst_act]
    exact act_act h ha (back_mem h ha) ((comm h _ _).eqTrans (back_mul h ha)) hi

theorem summand (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a)
    {i : PTm n} (hi : Γ ⊢[PRAAx] lt i (size p d)) :
    let z := args p d H a
    Γ ⊢[PRAAx] power p d H a (inst2 lengths i z) ≐
      power p d H a (succ (inst2 (Permutation.FS lengths forward) i z)) := by
  dsimp only
  rw [Permutation.inst2_FS]
  ipra_rw [lengths_at,lengths_at,forward_at,read_action h ha hi] using [subst_distance,subst_power]
  exact step_distance h ha (from_index h hi)

#print axioms sum_eq
#print axioms summand

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
