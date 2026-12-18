import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ResidueSum
import IPRADerivations.Foundations.FiniteImageIndicators

/-! # Vanishing of Ramanujan sums on fibers

A map need only identify exactly the indices with the same residue.
The conclusion holds for arbitrary target values, including those
outside the image. No representative function is required. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra exports
open LeanProofs.IPRA.Permutation (mB)
open LeanProofs.IPRA.Foundations.FiniteImageIndicators (col_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P d F x y i : PTm n} {A : PTm 2}

def sameFiber (A : PTm 2) (P F x i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift P) ⟶
    eqb (inst2 A (var 0) (Syn.shift x)) (inst2 A (Syn.shift i) (Syn.shift x)) ≐
      eqb (rem (var 0) (Syn.shift F)) (rem (Syn.shift i) (Syn.shift F)))

def fiberTerms (A : PTm 2) := signedDot (ZB.ofNat (colB (mB A))) samples

def fiber (A : PTm 2) (P x y : PTm n) :=
  (fiberTerms A).sum P (pairT (pairT y x) P)

ipra_subst sameFiber [subst_inst2,Syn.subst_shift,Syn.shift_subst]
ipra_subst fiber [ZB.subst_sum]

theorem fiber_term (A : PTm 2) (i P x y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((fiberTerms A).val i (pairT (pairT y x) P))
      (ZT.ofNat (eqb (inst2 A i x) y) * samples.val i P) := by
  apply ZT.derive
  unfold fiberTerms
  rw [ZT.toZ_eq (signedDot_val _ _ _ _ _), ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [ZB.toZ_val,ZB.ofNat,natEq (col_at _ _ _ _)]
  simp [inst2]

theorem fiber_hit (hp : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (e : Γ ⊢[PRAAx] P ≐ d*F) (hd : Γ ⊢[PRAAx] le two d)
    (v : Γ ⊢[PRAAx] sameFiber A P F x i) (hit : Γ ⊢[PRAAx] inst2 A i x ≐ y) :
    Γ ⊢[PRAAx] ZT.eq (fiber A P x y) (ZT.ofNat zero) := by
  apply ZT.derive
  rw [← ZT.toZ_eq (residue_sum hp e hd i)]
  apply ZB.toZ_sum_congr
  ipra_enter [hj] with [hit] using [ZB.subst_val,subst_inst2]
  have h := (Common.congrEqb (.eqRefl _) hit.eqSymm).eqTrans (v.allOpen.wk.impE hj)
  simp only [Syn.shift] at h
  apply ZT.derive
  rw [ZT.toZ_eq (fiber_term _ _ _ _ _),ZT.toZ_eq (signedDot_val _ _ _ _ _),
    ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_ofNat,natEq h]
  simp only [ZB.toZ_val,ZB.ofNat,natEq (residue_at _ _ _)]
  simp [inst2]

def residueFibers (A : PTm 2) (P F x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift P) ⟶
      sameFiber A (Syn.shift P) (Syn.shift F) (Syn.shift x) (var 0))

ipra_subst residueFibers [subst_sameFiber,Syn.subst_shift,Syn.shift_subst]

private theorem test_at
    (v : Γ ⊢[PRAAx] residueFibers A P F x)
    (hi : Γ ⊢[PRAAx] lt i P) : Γ ⊢[PRAAx] sameFiber A P F x i := by
  ipra_elim v at i with [hi] using [residueFibers,subst_sameFiber]

theorem fiber_zero (hp : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (e : Γ ⊢[PRAAx] P ≐ d*F) (hd : Γ ⊢[PRAAx] le two d)
    (v : Γ ⊢[PRAAx] residueFibers A P F x) (y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (fiber A P x y) (ZT.ofNat zero) := by
  let a := fiber A P x y
  ipra_cases (eq_or_ne (a.pos + zero) (zero + a.neg)) as [yes,no] with [v,hp,e,hd]
  · exact yes
  have bad : _ ⊢[PRAAx] neg (ZT.eq (fiber A P x y) (ZT.ofNat zero)) := no
  apply ZT.derive
  simp only [ZT.toZ_ofNat,Q.mk_zero,map_zero]
  apply ZB.toZ_sum_zero_of_all
  ipra_enter [hi] with [bad,hp,e,hd,v] using [ZT.subst_eq,subst_fiber,ZB.subst_val,subst_residueFibers]
  have w := test_at v hi
  have ne : _ ⊢[PRAAx] neg (inst2 A (var 0) (Syn.shift x) ≐ Syn.shift y) :=
    .impI (bad.wk.impE (fiber_hit hp.wk e.wk hd.wk w.wk .hyp0))
  apply ZT.derive
  simp only [Syn.shift] at ne
  rw [ZT.toZ_eq (fiber_term _ _ _ _ _),ZT.toZ_mul,ZT.toZ_ofNat,natEq (eqb_of_ne ne)]
  simp

#print axioms fiber_term
#print axioms fiber_zero

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
