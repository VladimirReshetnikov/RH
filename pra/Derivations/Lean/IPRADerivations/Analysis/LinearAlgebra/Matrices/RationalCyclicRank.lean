import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicOrbitTrace

/-! # Rank retained by imposing simultaneous cyclic constraints

If each orbit sum has trace at most b, the codimension is at most
f b / i. This estimate applies even if products of nontrivial
powers of different generators have fixed vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra
open RationalBlockTriangular
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matSub_self
  matAdd_sub_cancel matMul_sub_left matMul_sub_right)
open RationalLocalExceptional (matMul_add_left matMul_add_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalIndependentColumns (idempotent subst_idempotent complement selectedRank
  trace_of_retraction idempotent_trace fixes_right_mul product_idempotent loss_bound)
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_id)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalMatrixTraceAndProjectors (subst_matTrace)
open RationalOrthogonalBasis (natCode_inj subst_absorbRank)
open RationalDivision (rationalEq_of_eq)

def traceBound (T m i f b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    rationalLE (matTrace (orbitSum (entry (Syn.shift T) (var 0)) (Syn.shift m) (Syn.shift i))
      (Syn.shift m)) (natCode (Syn.shift b)))

def retained (G T m f : PTm n) := selectedRank G (product T m f) m m

ipra_subst traceBound [Syn.shift_subst,Syn.subst_shift]
ipra_subst retained [selectedRank,subst_absorbRank]

theorem trace_at {T m i f b j : PTm n}
    (h : Γ ⊢[PRAAx] traceBound T m i f b) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] rationalLE (matTrace (orbitSum (entry T j) m i) m) (natCode b) := by
  ipra_elim h at j with [hj] using
    [traceBound,subst_rationalLE,subst_matTrace,subst_orbitSum,subst_entry,subst_natCode]

theorem initial_rank (G T m : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m) :
    Γ ⊢[PRAAx] retained G T m zero ≐ m := by
  have fix := matMul_id_right (Γ := Γ) (product T m zero) m m
  have eq := trace_of_retraction G _ _ m m sym piv
    (matEq_trans (matMul_congr_left _ m m m (matEq_trans fix (matEq_of_eq (product_zero T m))))
      (matMul_id_left _ _ _))
  exact natCode_inj (rationalEq_of_eq (eq.eqSymm.eqTrans
    ((matTrace_congr_matEq (matEq_trans fix (matEq_of_eq (product_zero _ _)))).eqTrans (matTrace_id m))))

theorem commuting_prefix {T m f r : PTm n}
    (e : Γ ⊢[PRAAx] commuting T m f) (hr : Γ ⊢[PRAAx] le r f) :
    Γ ⊢[PRAAx] commuting T m r := by
  unfold commuting
  ipra_enter [hj] with [e,hr] using [subst_commuting,subst_centralizes,subst_entry]
  exact commuting_at e (lt_of_lt_of_le hj hr)

theorem periodic_prefix {T m i f r : PTm n}
    (p : Γ ⊢[PRAAx] periodic T m i f) (hr : Γ ⊢[PRAAx] le r f) :
    Γ ⊢[PRAAx] periodic T m i r := by
  unfold periodic
  ipra_enter [hj] with [p,hr] using [subst_periodic,subst_matEq,subst_power,subst_entry,subst_identityMat]
  exact periodic_at p (lt_of_lt_of_le hj hr)

theorem rank_step (G T m i f b j : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hi : Γ ⊢[PRAAx] le one i) (e : Γ ⊢[PRAAx] commuting T m f)
    (per : Γ ⊢[PRAAx] periodic T m i f) (h : Γ ⊢[PRAAx] traceBound T m i f b)
    (hj : Γ ⊢[PRAAx] lt j f)
    (ih : Γ ⊢[PRAAx] le (i*m) (i*retained G T m j + j*b)) :
    Γ ⊢[PRAAx] le (i*m) (i*retained G T m (succ j) + succ j*b) := by
  let A := entry T j
  let E := retract T m i j
  let F := cut A m i
  have aj := commuting_at e hj
  have pj := periodic_at per hj
  have e₀ := commuting_prefix e (le_of_lt hj)
  have p₀ := periodic_prefix per (le_of_lt hj)
  have old : Γ ⊢[PRAAx] idempotent E m :=
    fixes_right_mul _ _ (retract_fixes T m i j hi e₀ p₀)
  have new := cut_idempotent A m i hi pj
  have before := retract_trace G T m i j sym piv hi e₀ p₀
  have after := (matTrace_congr_matEq (retract_succ T m i j aj)).eqSymm.eqTrans
    (retract_trace G T m i (succ j) sym piv hi (commuting_prefix e hj) (periodic_prefix per hj))
  have lost := idempotent_trace G _ m sym piv (RationalIndependentColumns.complement_idempotent new)
  have loss : Γ ⊢[PRAAx] le (retained G T m j)
      (retained G T m (succ j) + selectedRank G (complement F m) m m) :=
    loss_bound G E F m _ _ _ sym piv old new (commute_retract i aj) before after lost
  have width := discarded G A m i b sym piv hi pj (trace_at h hj)
  ipra_le sl ih + 𝔞 i * sl loss + sl width

theorem retained_rank (G T m i f b : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hi : Γ ⊢[PRAAx] le one i) (e : Γ ⊢[PRAAx] commuting T m f)
    (per : Γ ⊢[PRAAx] periodic T m i f) (h : Γ ⊢[PRAAx] traceBound T m i f b) :
    Γ ⊢[PRAAx] le (i*m) (i*retained G T m f + f*b) := by
  ipra_induct_upto f using [subst_retained]
  · ipra_rw [initial_rank _ _ _ sym piv]
    ipra_le!
  · ipra_step [ih,hj] with [sym,piv,hi,e,per,h] using
      [subst_symmetric,subst_positivePivots,subst_commuting,subst_periodic,subst_traceBound,subst_retained]
    exact rank_step _ _ _ _ _ _ _ sym piv hi e per h hj ih

#print axioms retained_rank

end LeanProofs.IPRA.Analysis.RationalCyclicAction
