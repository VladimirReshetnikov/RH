import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantSubspace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitSecondMoment
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTargetAverage

/-! # Restrict an entire family of operators to an invariant image

The restricted matrices retain the same group indices, forward
translations and inverse translations as the ambient action. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalInvariantSubspace

open_ipra
open RationalMatrixAlgebra
open RationalCyclicAction (commutes subst_commutes)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMetricTraceInequalities (isMetricIsometry subst_isMetricIsometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}
open RationalProjectedEnergy (preserves preserves_at subst_preserves leftAction action_at subst_leftAt
  subst_leftAction)
open RationalIndependentColumns (isometries subst_isometries isometry_at)

variable {U p q : PTm 2} {E B L G N m r y w : PTm n}

def data (B L m r y : PTm n) := pairT B (pairT L (pairT m (pairT r y)))
ipra_subst data [subst_pairT]

def action (U : PTm 2) : PTm 2 :=
  let z := var 1
  let v := sndT (sndT z)
  restrict (fstT z) (fstT (sndT z)) (inst2 U (var 0) (sndT (sndT v))) (fstT v) (fstT (sndT v))

theorem eval_action (U : PTm 2) (i B L m r y : PTm n) :
    Γ ⊢[PRAAx] inst2 (action U) i (data B L m r y) ≐ restrict B L (inst2 U i y) m r := by
  ipra_eval [action,data,subst_restrict,subst_inst2]
  change Γ ⊢[PRAAx] restrict B L (inst2 U i (sndT (sndT (sndT (sndT (data B L m r y)))))) m r ≐ _
  have e : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT (data B L m r y)))) ≐ y := by
    ipra_eval [data]
  ipra_rw [e] using [subst_restrict,subst_inst2]

theorem restricted_isometries
    (split : Γ ⊢[PRAAx] matEq (matMul B L m r m) E m m)
    (fixed : Γ ⊢[PRAAx] matEq (matMul E B m m r) B m r)
    (comm : Γ ⊢[PRAAx] preserves U E N m y)
    (iso : Γ ⊢[PRAAx] isometries U G N m y) :
    Γ ⊢[PRAAx] isometries (action U) (metricGram G B m r) N r (data B L m r y) := by
  unfold isometries
  ipra_enter [hg] with [split,fixed,comm,iso] using [subst_matEq,subst_matMul,subst_preserves,
    subst_isometries,subst_isMetricIsometry,subst_metricGram,subst_inst2,subst_data]
  ipra_rw [eval_action] using [subst_isMetricIsometry]
  exact restrict_isometry split fixed (preserves_at comm hg) (isometry_at iso hg)

theorem action_mul {g h : PTm n}
    (act : Γ ⊢[PRAAx] leftAction U p q N m y w)
    (hg : Γ ⊢[PRAAx] lt g N) (hh : Γ ⊢[PRAAx] lt h N) :
    Γ ⊢[PRAAx] matEq (inst2 U (inst2 p h (pairT g w)) y)
      (matMul (inst2 U g y) (inst2 U h y) m m m) m m := by
  have prod := (action_at act hg).andE₂
  ipra_elim prod at h with [hh] using [subst_matEq,subst_matMul,subst_inst2,subst_pairT]

theorem action_product {g h k : PTm n}
    (split : Γ ⊢[PRAAx] matEq (matMul B L m r m) E m m)
    (fixed : Γ ⊢[PRAAx] matEq (matMul E B m m r) B m r)
    (comm : Γ ⊢[PRAAx] commutes E (inst2 U h y) m)
    (prod : Γ ⊢[PRAAx] matEq (inst2 U k y) (matMul (inst2 U g y) (inst2 U h y) m m m) m m) :
    let R := fun i => inst2 (action U) i (data B L m r y)
    Γ ⊢[PRAAx] matEq (R k) (matMul (R g) (R h) r r r) r r := by
  have eq (i : PTm n) := matEq_of_eq (Γ := Γ) (M := r) (N := r) (eval_action U i B L m r y)
  refine matEq_trans (eq k) (matEq_trans (restrict_product split fixed comm prod) (matEq_symm ?_))
  exact matEq_trans (matMul_congr_left _ r r r (eq g)) (matMul_congr_right _ r r r (eq h))

theorem restricted_action
    (split : Γ ⊢[PRAAx] matEq (matMul B L m r m) E m m)
    (fixed : Γ ⊢[PRAAx] matEq (matMul E B m m r) B m r)
    (comm : Γ ⊢[PRAAx] preserves U E N m y)
    (act : Γ ⊢[PRAAx] leftAction U p q N m y w) :
    Γ ⊢[PRAAx] leftAction (action U) p q N r (data B L m r y) w := by
  unfold leftAction
  ipra_enter [hg] with [split,fixed,comm,act] using [subst_matEq,subst_matMul,subst_preserves,
    subst_leftAction,subst_leftAt,subst_data]
  refine .andI (action_at act hg).andE₁ ?_
  ipra_enter [hh] with [hg,split,fixed,comm,act] using [subst_matEq,subst_matMul,subst_preserves,
    subst_leftAction,subst_inst2,subst_pairT,subst_data]
  exact action_product split fixed (preserves_at comm hh) (action_mul act hg hh)

#print axioms eval_action
#print axioms restricted_isometries
#print axioms restricted_action

end LeanProofs.IPRA.Analysis.RationalInvariantSubspace
