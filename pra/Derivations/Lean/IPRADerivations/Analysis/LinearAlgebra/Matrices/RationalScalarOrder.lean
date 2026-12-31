import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarRing

/-! # Nonnegative and positive rational scalars

The two predicates record iPRA proofs about representatives. In a context
with free parameters there may be no proof of either sign. Sums and
products of certified nonnegative factors suffice for order comparisons. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalScalarRing

open_ipra
open RationalArgmin (rationalLE)
open RationalDivision (positive rationalEq_add_zero_left)
open RationalGaussianEmbedding (scalarZero)
open RationalOrderLaws (rationalLE_of_rationalEq_left rationalLE_of_rationalEq_right
  rationalLE_iff_zero_le_subtract rationalLE_add_nonneg rationalLE_of_add_nonneg
  product_nonneg sq_nonneg positive_nonneg positive_mul positive_of_rationalEq positive_of_le_pos
  cancel_positive_rationalLE)
open RationalSignedInteger (natCode natCode_add natCode_congr)
open RationalRepresentationOrder (scalar_one_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y : Scalar Γ} {a b : PTm n}

theorem value_num (k : ℕ) : value Γ (natCode (num k)) = (k : Scalar Γ) := by
  induction k with
  | zero => exact value_zero.trans (Nat.cast_zero.symm)
  | succ k ih =>
    rw [Nat.cast_succ, ← ih]
    exact exactEq ((natCode_congr (succ_eq_add_one (num k))).eqTrans (natCode_add _ _).eqSymm)

def NN (x : Scalar Γ) := ∃ a, x = value Γ a ∧ (Γ ⊢[PRAAx] rationalLE scalarZero a)
def Pos (x : Scalar Γ) := ∃ a, x = value Γ a ∧ (Γ ⊢[PRAAx] positive a)

theorem nonneg (h : Γ ⊢[PRAAx] rationalLE scalarZero a) : NN (value Γ a) := ⟨a, rfl, h⟩
theorem pos (h : Γ ⊢[PRAAx] positive a) : Pos (value Γ a) := ⟨a, rfl, h⟩

theorem deriveNN (h : NN (value Γ a)) : Γ ⊢[PRAAx] rationalLE scalarZero a := by
  obtain ⟨b, e, hb⟩ := h
  exact rationalLE_of_rationalEq_right (derive e.symm) hb

theorem derivePos (h : Pos (value Γ a)) : Γ ⊢[PRAAx] positive a := by
  obtain ⟨b, e, hb⟩ := h
  exact positive_of_rationalEq hb (derive e.symm)

theorem nonnegDiff (h : Γ ⊢[PRAAx] rationalLE a b) : NN (value Γ b - value Γ a) :=
  nonneg ((rationalLE_iff_zero_le_subtract _ _).iffMp h)

theorem deriveLE (h : NN (value Γ b - value Γ a)) : Γ ⊢[PRAAx] rationalLE a b :=
  (rationalLE_iff_zero_le_subtract _ _).iffMpr (deriveNN h)

theorem Pos.nonneg (h : Pos x) : NN x := by
  obtain ⟨a, rfl, ha⟩ := h
  exact RationalScalarRing.nonneg (positive_nonneg ha)

theorem NN.add (hx : NN x) (hy : NN y) : NN (x + y) := by
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, rfl, hb⟩ := hy
  exact nonneg (rationalLE_of_rationalEq_left (rationalEq_add_zero_left _) (rationalLE_add_nonneg ha hb))

theorem NN.mul (hx : NN x) (hy : NN y) : NN (x * y) := by
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, rfl, hb⟩ := hy
  exact nonneg (product_nonneg ha hb)

theorem Pos.add (hx : Pos x) (hy : NN y) : Pos (x + y) := by
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, rfl, hb⟩ := hy
  exact pos (positive_of_le_pos ha (rationalLE_of_add_nonneg hb (RationalDivision.rationalEq_refl _)))

theorem Pos.mul (hx : Pos x) (hy : Pos y) : Pos (x * y) := by
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, rfl, hb⟩ := hy
  exact pos (positive_mul ha hb)

theorem Pos.cancel (hx : Pos x) (h : NN (x*y)) : NN y := by
  obtain ⟨a, rfl, ha⟩ := hx
  induction y using ind with | h b =>
  exact RationalScalarRing.nonneg (cancel_positive_rationalLE ha (rationalLE_of_rationalEq_left
    (RationalDivision.rationalEq_of_eq (RationalDivision.multiply_zero_right _).eqSymm) (deriveNN h)))

theorem square (x : Scalar Γ) : NN (x^2) := by
  rw [pow_two]
  induction x using ind
  exact nonneg (sq_nonneg _)

theorem unit : Pos (1 : Scalar Γ) := pos scalar_one_positive

theorem natural (k : ℕ) : NN (k : Scalar Γ) := by
  rw [← value_num]
  exact nonneg (RationalRepresentationOrder.natCode_nonneg_rat _)

/-- Normalize polynomial expressions in the quotient of rational codes. -/
syntax "ipra_scalar_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| ipra_scalar_norm $[[$ls,*]]? $[$loc]?) => do
    let extra := (ls.map (·.getElems)).getD #[]
    `(tactic| simp only [$extra,*,value_add,value_mul,value_neg,value_sub,value_zero,value_one,value_num,
      Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] $[$loc]?)

#print axioms value_num
#print axioms nonneg
#print axioms pos
#print axioms deriveNN
#print axioms derivePos
#print axioms nonnegDiff
#print axioms deriveLE
#print axioms Pos.nonneg
#print axioms NN.add
#print axioms NN.mul
#print axioms Pos.add
#print axioms Pos.mul
#print axioms Pos.cancel
#print axioms square
#print axioms unit
#print axioms natural

end LeanProofs.IPRA.Analysis.RationalScalarRing
