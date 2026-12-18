import IPRADerivations.Foundations.SignedReindex
import IPRADerivations.Foundations.SignedSampledColumns
import IPRADerivations.Foundations.BoundedInverse

/-! # Signed sums along a bounded injection

The injection and the two summands can have different parameters.
Use the bounded preimage to recover the original index. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedInjection

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthFiniteInvolution (boundedLeftInverse)
open BoundedInverse
open SignedSampledColumns (sample sample_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N x y z i : PTm n} {P : PTm 2} {f g : ZB}

private def push (P : PTm 2) : PTm 2 := inst2 P (var 0) (sndT (fstT (var 1)))

private def pull (P : PTm 2) : PTm 2 :=
  boundedPreimage P (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)

private theorem push_at (P : PTm 2) (N z x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (push P) i (pairT (pairT N z) x) ≐ inst2 P i z := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT (pairT N z) x] (inst2 P (var 0) (sndT (fstT (var 1)))) ≐ _
  simp only [subst_inst2,subst_sndT,subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 _ (.eqRefl _) (fst_pair _ _).sndE

private theorem pull_at (P : PTm 2) (N z x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (pull P) i (pairT (pairT N z) x) ≐ boundedPreimage P N z i := by
  ipra_eval [pull,subst_boundedPreimage]

private theorem recovers (x : PTm n) (b : Γ ⊢[PRAAx] boundedRange P N z)
    (h : Γ ⊢[PRAAx] boundedInjective P N z) :
    Γ ⊢[PRAAx] boundedLeftInverse (push P) (pull P) N (pairT (pairT N z) x) := by
  unfold boundedLeftInverse
  ipra_enter [hi] with [b,h] using [subst_inst2,subst_boundedInjective,subst_boundedInto,boundedRange]
  have k := bounded_into_at _ _ _ _ _ b hi
  have r := bounded_preimage_spec _ _ _ _ b h k
  ipra_rw [push_at,pull_at] using [subst_inst2]
  exact .andI k (bounded_injective_at _ _ _ _ _ h r.andE₁ hi r.andE₂)

private theorem lift_val (f : ZB) (i x z : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((sample (var 0) f).val i (pairT z x)) (f.val i x) :=
  sample_at _ _ _ _ _

theorem sum_eq (b : Γ ⊢[PRAAx] boundedRange P N z) (h : Γ ⊢[PRAAx] boundedInjective P N z)
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (f.val (inst2 P (var 0) (Syn.shift z)) (Syn.shift x)) (g.val (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ZT.eq (f.sum N x) (g.sum N y) := by
  apply ZT.derive
  refine Eq.trans (b := ZT.toZ Γ ((sample (var 0) f).sum N (pairT (pairT N z) x))) ?_ ?_
  · apply ZB.toZ_sum_congr
    ipra_enter [_hi] using [ZB.subst_val]
    exact ZT.derive (ZT.toZ_eq (lift_val _ _ _ _)).symm
  refine ZT.toZ_eq (SignedReindex.sum_eq (recovers x b h) ?_)
  ipra_enter [hi] using [ZB.subst_val,subst_inst2]
  ipra_rw [push_at] using [ZT.subst_eq,ZB.subst_val]
  exact ZT.derive ((ZT.toZ_eq (lift_val _ _ _ _)).trans (ZT.toZ_eq (e.allOpen.wk.impE hi)))

#print axioms sum_eq

end LeanProofs.IPRA.Foundations.SignedInjection
