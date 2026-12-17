import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationSum

/-! # Extend a permutation of a single fiber by the identity

The forward and inverse programs are tested only on the fiber. Both
use the same parameter, separate from the argument of the label. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalPermutationSum

open_ipra
open GaussianRationalPermutationSum (boundedRange inverseLaw)
open RationalArithmetic (select select_one select_zero subst_select)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag p q : PTm 2} {j N z u i : PTm n}

def fiberData (j z u : PTm n) := pairT j (pairT z u)

ipra_subst fiberData

def onFiber (tag p : PTm 2) : PTm 2 :=
  let v := sndT (var 1)
  select (eqb (inst2 tag (var 0) (fstT v)) (fstT (var 1)))
    (var 0) (inst2 p (var 0) (sndT v))

theorem onFiber_at (tag p : PTm 2) (i j z u : PTm n) :
    Γ ⊢[PRAAx] inst2 (onFiber tag p) i (fiberData j z u) ≐
      select (eqb (inst2 tag i z) j) i (inst2 p i u) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,fiberData j z u] (onFiber tag p) ≐ _
  simp only [onFiber,subst_select,subst_eqb,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [fiberData,subst_select,subst_eqb,subst_inst2]

theorem onFiber_hit (p : PTm 2) (u : PTm n) (hit : Γ ⊢[PRAAx] inst2 tag i z ≐ j) :
    Γ ⊢[PRAAx] inst2 (onFiber tag p) i (fiberData j z u) ≐ inst2 p i u :=
  (onFiber_at _ _ _ _ _ _).eqTrans (select_one _ _ _ (eqb_of_eq hit))

theorem onFiber_miss (p : PTm 2) (u : PTm n) (miss : Γ ⊢[PRAAx] neg (inst2 tag i z ≐ j)) :
    Γ ⊢[PRAAx] inst2 (onFiber tag p) i (fiberData j z u) ≐ i :=
  (onFiber_at _ _ _ _ _ _).eqTrans (select_zero _ _ _ (eqb_of_ne miss))

def fiberLaw (tag p q : PTm 2) (N j z u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 tag (var 0) (Syn.shift z) ≐ Syn.shift j ⟶
    let k := inst2 p (var 0) (Syn.shift u)
    lt k (Syn.shift N) ⋏ (inst2 tag k (Syn.shift z) ≐ Syn.shift j) ⋏
      (inst2 q k (Syn.shift u) ≐ var 0))

ipra_subst fiberLaw [Syn.shift_subst,Syn.subst_shift,subst_inst2]

theorem fiberLaw_at (h : Γ ⊢[PRAAx] fiberLaw tag p q N j z u)
    (hi : Γ ⊢[PRAAx] lt i N) (hit : Γ ⊢[PRAAx] inst2 tag i z ≐ j) :
    let k := inst2 p i u
    Γ ⊢[PRAAx] lt k N ⋏ (inst2 tag k z ≐ j) ⋏ (inst2 q k u ≐ i) := by
  ipra_elim h at i with [hi,hit] using [fiberLaw,subst_inst2]

theorem fiber_step (h : Γ ⊢[PRAAx] fiberLaw tag p q N j z u) (hi : Γ ⊢[PRAAx] lt i N) :
    let v := fiberData j z u
    let k := inst2 (onFiber tag p) i v
    Γ ⊢[PRAAx] lt k N ⋏ (inst2 (onFiber tag q) k v ≐ i) := by
  intro v k
  unfold k v
  ipra_rcases eq_or_ne (inst2 tag i z) j as hit | miss with [h,hi]
  · have step := fiberLaw_at h hi hit
    ipra_rw [onFiber_hit p u hit] using [subst_inst2]
    exact .andI step.andE₁ ((onFiber_hit q u step.andE₂.andE₁).eqTrans step.andE₂.andE₂)
  ipra_rw [onFiber_miss p u miss] using [subst_inst2]
  exact .andI hi (onFiber_miss q u miss)

theorem fiber_laws (h : Γ ⊢[PRAAx] fiberLaw tag p q N j z u) :
    let v := fiberData j z u
    Γ ⊢[PRAAx] boundedRange (onFiber tag p) N v ⋏ inverseLaw (onFiber tag p) (onFiber tag q) N v := by
  dsimp only [boundedRange,inverseLaw]
  refine .andI ?_ ?_
  · ipra_enter [hi] with [h] using [subst_fiberLaw,subst_inst2,subst_fiberData]
    exact (fiber_step h hi).andE₁
  ipra_enter [hi] with [h] using [subst_fiberLaw,subst_inst2,subst_fiberData]
  exact (fiber_step h hi).andE₂

theorem permutes_fiber (h : Γ ⊢[PRAAx] fiberLaw tag p q N j z u)
    (inv : Γ ⊢[PRAAx] fiberLaw tag q p N j z u) :
    Γ ⊢[PRAAx] permutes (onFiber tag p) (onFiber tag q) N (fiberData j z u) := by
  have a := fiber_laws h
  have b := fiber_laws inv
  exact .andI a.andE₁ (.andI b.andE₁ (.andI a.andE₂ b.andE₂))

#print axioms fiber_step
#print axioms permutes_fiber

end LeanProofs.IPRA.Analysis.RationalPermutationSum
