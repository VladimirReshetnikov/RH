import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.InterlacedSigns
import IPRADerivations.Core.MultiSums
import IPRADerivations.Core.SignedLinearCombination
import IPRADerivations.Foundations.SignedTupleSum

/-! # Affine changes of the values in a finite difference table

Multiplying the values scales every difference. Adding a constant
changes just the entry of order zero at each sample. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open ModelCompleteness (PRAModel)

private def param {n : ℕ} (a : ZT 1) (y : PTm n) : ZT n :=
  ⟨inst1 a.pos y, inst1 a.neg y⟩

private theorem subst_param {n m : ℕ} (σ : Fin n → PTm m) (a : ZT 1) (y : PTm n) :
    (param a y).subst σ = param a (Syn.subst σ y) := by
  simp only [param, ZT.subst, subst_inst1]

private def expression (f : ZT 2) (α β : ZT 1) : ZT 3 :=
  param α (var 2) * entry f (var 0) (pairT (var 1) (var 2)) +
    ZT.ofNat (eqb (var 0) zero) * param β (var 2)

def affine (f : ZT 2) (α β : ZT 1) : ZT 2 :=
  let b := ZB.bundle (expression f α β)
  ⟨b.pos, b.neg⟩

variable {Γ : List (Fm PTm 1)}

theorem entry_affine (f : ZT 2) (α β : ZT 1) (j i : PTm 1) :
    Γ ⊢[PRAAx] ZT.eq (entry (affine f α β) j (pairT i (var 0)))
      (α * entry f j (pairT i (var 0)) + ZT.ofNat (eqb j zero) * β) := by
  have h := ZB.bundle_at (Γ := Γ) (expression f α β) j ![i, var 0]
  simp only [expression, ZT.subst_add, ZT.subst_mul, subst_param, subst_entry,
    subst_pairT, ZT.subst_ofNat, subst_eqb, Syn.subst_var, ConciseIPRA.PTm.subst_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
  simp only [Matrix.tail_cons, Matrix.head_cons, param, inst1_var] at h
  exact h

theorem affine_zero (f : ZT 2) (α β : ZT 1) (i : PTm 1) :
    Γ ⊢[PRAAx] ZT.eq (entry (affine f α β) zero (pairT i (var 0)))
      (α * entry f zero (pairT i (var 0)) + β) := by
  have bit : Γ ⊢[PRAAx] eqb zero zero ≐ one := eqb_of_eq (.eqRefl _)
  ipra_lc ZT.toZ_eq (entry_affine f α β zero i) + ZT.toZ Γ β * natEq bit

theorem differences.affine {M : PRAModel} {x : M.V} {f : ZT 2} {d N : PTm 1}
    (h : differences M x f d N) (α β : ZT 1) :
    differences M x (RowVariation.affine f α β) d N := by
  intro i hi
  obtain ⟨last, rows⟩ := h i hi
  constructor
  · ipra_derive [last]
    ipra_zlc entry_affine f α β d i - entry_affine f α β d (succ i) + ZT.toZ _ α * last
  · intro j hj
    ipra_derive [step := rows j hj]
    ipra_lc ZT.toZ_eq (entry_affine f α β j (succ i)) - ZT.toZ_eq (entry_affine f α β j i) -
      ZT.toZ_eq (entry_affine f α β (succ j) i) + ZT.toZ _ α * ZT.toZ_eq step -
      ZT.toZ _ β * natEq (eqb_zero_of_gt (Common.lt_succ_of_le (zero_le j)))

#print axioms entry_affine
#print axioms affine_zero
#print axioms differences.affine

end LeanProofs.IPRA.Analysis.RowVariation
