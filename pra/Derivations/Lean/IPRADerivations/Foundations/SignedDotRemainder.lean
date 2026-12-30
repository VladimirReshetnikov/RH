import IPRADerivations.Foundations.SignedDotProduct
import IPRADerivations.DiophantineNumberTheory.SignedRemainders

/-! # Reduction of signed dot products

A single correction sum accounts for every discarded multiple of the
modulus. The remaining dot product uses only natural digits. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.ZB

open_ipra
open LeanProofs.IPRA.Foundations.SignedSumDifference (sum_step)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (remainder quotient subst_remainder subst_quotient euclidean same_residue remainder_nat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A natural digit at each index, with modulus and parameter packed together. -/
def digit (f : ZB) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 1 (var 1)))
    (remainder (f.val (var 0) (var 2)) (var 1) : PTm 3)

theorem digit_at (f : ZB) (m x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (digit f) i (pairT m x) ≐ remainder (f.val i x) m := by
  refine (subst_pairVector_eq (Γ := Γ) (k := 1)
    (remainder (f.val (var 0) (var 2)) (var 1) : PTm 3) i ![m,x]).eqTrans ?_
  rw [subst_remainder,subst_val]
  exact .eqRefl _

def digitBody (f g : ZB) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 1 (var 1)))
    (inst2 (digit f) (var 0) (var 1) * inst2 (digit g) (var 0) (var 2) : PTm 3)

theorem digitBody_at (f g : ZB) (x y m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (digitBody f g) i (pairT (pairT m x) (pairT m y)) ≐
      remainder (f.val i x) m * remainder (g.val i y) m := by
  refine (subst_pairVector_eq (Γ := Γ) (k := 1)
    (inst2 (digit f) (var 0) (var 1) * inst2 (digit g) (var 0) (var 2) : PTm 3)
    i ![pairT m x,pairT m y]).eqTrans ?_
  rw [PTm.subst_mul,subst_inst2,subst_inst2]
  exact congrMul (digit_at f m x i) (digit_at g m y i)

def digitDot (f g : ZB) (N x y m : PTm n) :=
  ap2 (sumF (digitBody f g)) N (pairT (pairT m x) (pairT m y))

ipra_subst digitDot [subst_ap2,subst_pairT]

private def carryTerm (a b : ZT n) (m : PTm n) :=
  quotient a m * b + ZT.ofNat (remainder a m) * quotient b m

private def dotCarry (f g : ZB) :=
  bundle (k := 2) (carryTerm (f.val (var 0) (var 2)) (g.val (var 0) (var 3)) (var 1))

private theorem dotCarry_at (f g : ZB) (x y m i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((dotCarry f g).val i (pairT m (pairT x y)))
      (carryTerm (f.val i x) (g.val i y) m) := by
  have h := bundle_at (Γ := Γ) (k := 2)
    (carryTerm (f.val (var 0) (var 2)) (g.val (var 0) (var 3)) (var 1)) i ![m,x,y]
  simp only [carryTerm,ZT.subst_mul,ZT.subst_add,ZT.subst_ofNat,
    subst_remainder,subst_quotient,subst_val] at h
  exact h

private theorem digit_expand (a b : ZT n) (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] ZT.eq (a*b)
      (ZT.ofNat (remainder a m * remainder b m) + ZT.ofNat m * carryTerm a b m) := by
  unfold carryTerm
  ipra_lc ZT.toZ Γ b * ZT.toZ_eq (euclidean a m hm).andE₁ +
    𝔞 (remainder a m) * ZT.toZ_eq (euclidean b m hm).andE₁

private theorem digit_cell (f g : ZB) (i x y m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] ZT.eq ((dotBody f g).val i (pairT x y))
      ((ofNat (digitBody f g)).val i (pairT (pairT m x) (pairT m y)) +
       ZT.ofNat m * (dotCarry f g).val i (pairT m (pairT x y))) := by
  have read (t : PTm 2) (z : PTm n) :
      (ofNat t).val i z = ZT.ofNat (inst2 t i z) := by
    simp only [val,ofNat,inst2,PTm.subst_zero]
    rfl
  apply ZT.derive
  rw [ZT.toZ_eq (dot_at f g x y i),ZT.toZ_add,ZT.toZ_mul (ZT.ofNat m) _,
    ZT.toZ_eq (dotCarry_at f g x y m i),read,ZT.toZ_ofNat,
    natEq (digitBody_at f g x y m i)]
  simpa only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat] using
    ZT.toZ_eq (digit_expand (f.val i x) (g.val i y) m hm)

/-- Reduction of a signed dot product agrees with reduction of the sum of
products of the entrywise natural digits, for every positive modulus. -/
theorem dot_remainder (f g : ZB) (N x y m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] remainder (dot f g N x y) m ≐ rem (digitDot f g N x y m) m := by
  have h := sum_step (Γ := Γ) (dotBody f g) (ofNat (digitBody f g)) (dotCarry f g)
    N (pairT x y) (pairT (pairT m x) (pairT m y)) (pairT m (pairT x y)) (ZT.ofNat m) (by
      ipra_enter [_hi] with [hm] using [subst_pairT,ZT.subst_ofNat]
      exact digit_cell f g _ _ _ _ hm)
  rw [toZ_sum_ofNat] at h
  refine (same_residue m _ (ZT.ofNat (digitDot f g N x y m))
    ((dotCarry f g).sum N (pairT m (pairT x y))) hm ?_).eqTrans (remainder_nat _ _ hm)
  apply ZT.derive
  rw [ZT.toZ_sub,ZT.toZ_ofNat,ZT.toZ_mul]
  exact sub_eq_iff_eq_add'.mpr h

#print axioms digit_at
#print axioms digitBody_at
#print axioms subst_digitDot
#print axioms dot_remainder

end LeanProofs.IPRA.ZB
