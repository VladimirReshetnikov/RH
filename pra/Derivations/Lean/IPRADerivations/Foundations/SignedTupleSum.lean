import IPRADerivations.Foundations.SignedSumLemmas
import IPRADerivations.Foundations.SignedSumDifference

/-! # Signed bodies with a tuple of parameters

Package any positive number of parameters in a single term. The evaluation
law substitutes the parameters into the original signed expression. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.ZB

open_ipra
open LeanProofs.IPRA.Foundations.SignedSumDifference (sum_step)

variable {n k : ℕ} {Γ : List (Fm PTm n)}

def bundle (f : ZT (k+2)) : ZB :=
  let z := f.subst (Matrix.vecCons (var 0) (pairVectorField k (var 1)))
  ⟨z.pos,z.neg⟩

theorem bundle_at (f : ZT (k+2)) (j : PTm n) (xs : Fin (k+1) → PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((bundle f).val j (pairVector k xs))
      (f.subst (Matrix.vecCons j xs)) :=
  ZT.eq_of_parts (subst_pairVector_eq f.pos j xs) (subst_pairVector_eq f.neg j xs)

def weighted (b : ZB) : ZB :=
  bundle (⟨var 1,var 2⟩ * b.val (var 0) (var 3) : ZT 4)

def args (K : ZT n) (y : PTm n) := pairT K.pos (pairT K.neg y)

theorem weighted_at (b : ZB) (K : ZT n) (j y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (b.weighted.val j (args K y)) (K * b.val j y) := by
  have h := bundle_at (Γ := Γ) (⟨var 1,var 2⟩ * b.val (var 0) (var 3) : ZT 4)
    j ![K.pos,K.neg,y]
  rw [ZT.subst_mul,subst_val] at h
  exact h

private theorem args_shift (K : ZT n) (x : PTm n) :
    Syn.shift (args K x) = args (K.subst fun i => var i.succ) (Syn.shift x) := by
  simp only [args,shift_pairT]
  rfl

theorem weighted_sum (b : ZB) (K : ZT n) (N y : PTm n) :
    ZT.toZ Γ (b.weighted.sum N (args K y)) = ZT.toZ Γ K * ZT.toZ Γ (b.sum N y) := by
  refine toZ_sum_scale _ _ _ _ _ _ (.allI (.impI ?_))
  rw [args_shift]
  exact weighted_at _ _ _ _

/-- Sum a homogeneous relation with unrelated parameters in each term. -/
theorem sum_linear (a b c : ZB) (N x y z : PTm n) (A B C : ZT n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq ((A.subst fun i => var i.succ) * a.val (var 0) (Syn.shift x))
        ((B.subst fun i => var i.succ) * b.val (var 0) (Syn.shift y) +
          (C.subst fun i => var i.succ) * c.val (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] ZT.eq (A * a.sum N x) (B * b.sum N y + C * c.sum N z) := by
  apply ZT.derive
  simp only [ZT.toZ_add,ZT.toZ_mul]
  rw [← weighted_sum,← weighted_sum (b := b)]
  refine sum_step _ _ _ _ _ _ _ _ (.allI (.impI ?_))
  rw [args_shift,args_shift]
  apply ZT.derive
  rw [ZT.toZ_eq (weighted_at _ _ _ _),ZT.toZ_add, ZT.toZ_eq (weighted_at _ _ _ _),← ZT.toZ_add]
  exact ZT.toZ_eq (h.allOpen.wk.impE Prf.hyp0)

#print axioms bundle_at
#print axioms weighted_at
#print axioms weighted_sum
#print axioms sum_linear

end LeanProofs.IPRA.ZB
