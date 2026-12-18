import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKernelCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPivotComparison

/-! # The section equation on a translate of the old kernel

If R kills every old lower block and splits the new generator E,
it splits the entire translate by E. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m d t j y w E i : PTm n} {V W C R : PTm 2}

def boundedOutputs (C : PTm 2) (p m d j y : PTm n) :=
  Fm.all (lt (var 0) (candidates (Syn.shift p) (Syn.shift m) (Syn.shift d) (Syn.shift j)) ⟶
    lt (inst2 C (var 0) (pairT (Syn.shift j) (Syn.shift y)))
      (size (Syn.shift p) (Syn.shift m) (Syn.shift d)))

ipra_subst boundedOutputs [Syn.shift_subst,Syn.subst_shift,subst_candidates,subst_inst2,subst_size]

theorem boundedOutputs_at (h : Γ ⊢[PRAAx] boundedOutputs C p m d j y)
    (hi : Γ ⊢[PRAAx] lt i (candidates p m d j)) :
    Γ ⊢[PRAAx] lt (inst2 C i (pairT j y)) (size p m d) := by
  unfold boundedOutputs at h
  ipra_elim h at i with [hi] using [subst_candidates,subst_inst2,subst_size]

theorem sections_of_offset (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] boundedOutputs C p m d j y)
    (hv : Γ ⊢[PRAAx] annihilates V R p m d t (pw p d) j y w)
    (he : Γ ⊢[PRAAx] mul p d t d (inst2 R j w) E ≐ unit p d)
    (hw : Γ ⊢[PRAAx] offset V W p m d t j y E) :
    Γ ⊢[PRAAx] sections W C R p m d t (pw p d) j y w := by
  unfold sections
  ipra_enter [hi] with [hp,hc,hv,he,hw] using
    [subst_boundedOutputs,subst_annihilates,subst_mul,subst_inst2,subst_unit,subst_offset,subst_size]
  refine .andI (boundedOutputs_at hc hi) ?_
  exact (mul_eq _ _ _ _ (.eqRefl _) (offset_at hw hi)).eqTrans
    ((mul_add _ _ _ _ _ _ hp).eqTrans
      ((add_eq _ _ _ (annihilates_at hv hi) he).eqTrans
        ((add_comm _ _ _ _ hp).eqTrans (add_zero hp (unit_lt _ hp)))))

#print axioms sections_of_offset

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
