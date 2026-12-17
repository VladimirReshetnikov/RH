import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeInverse

/-! # Relative products stay inside the list of invertible matrices

The relative product A⁻¹B solves AX = B. Translation by A is its
inverse on the bounded invertible codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q d a b v i j : PTm n}

variable {x y : PTm n}

theorem mul_congr (q d : PTm n) (ea : Γ ⊢[PRAAx] a ≐ x) (eb : Γ ⊢[PRAAx] b ≐ y) :
    Γ ⊢[PRAAx] mul q d a b ≐ mul q d x y := by
  ipra_congr (mul (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl q,.eqRefl d,ea,eb] using [subst_mul]

theorem cancel_middle (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] lt a (size q d))
    (e : Γ ⊢[PRAAx] mul q d b x ≐ identity q d) :
    Γ ⊢[PRAAx] mul q d (mul q d a b) x ≐ a :=
  (mul_assoc _ _ _ _ hq).eqTrans ((mul_congr _ _ (.eqRefl _) e).eqTrans (mul_identity hq ha))

theorem reverse_product (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] lt a (size q d))
    (e : Γ ⊢[PRAAx] mul q d b x ≐ identity q d) (f : Γ ⊢[PRAAx] mul q d a y ≐ identity q d) :
    Γ ⊢[PRAAx] mul q d (mul q d a b) (mul q d x y) ≐ identity q d :=
  (mul_assoc _ _ _ _ hq).eqSymm.eqTrans
    ((mul_congr _ _ (cancel_middle hq ha e) (.eqRefl _)).eqTrans f)

theorem mul_unit (hq : Γ ⊢[PRAAx] le two q)
    (ha : Γ ⊢[PRAAx] isUnit q d a) (hb : Γ ⊢[PRAAx] isUnit q d b) :
    Γ ⊢[PRAAx] isUnit q d (mul q d a b) := by
  have pos := le_trans Common.one_le_two hq
  have rev := mul_lt d (inv q d b) (inv q d a) pos
  exact unit_of_inverse (mul_lt _ _ _ pos) (.andI rev (.andI
    (reverse_product hq ha.andE₁ hb.andE₂.andE₂.andE₁ ha.andE₂.andE₂.andE₁)
    (reverse_product hq hb.andE₂.andE₁ ha.andE₂.andE₂.andE₂ hb.andE₂.andE₂.andE₂)))

def relative (q d a b : PTm n) := mul q d (inv q d a) b
ipra_subst relative [subst_mul,subst_inv]

theorem relative_unit (hq : Γ ⊢[PRAAx] le two q)
    (ha : Γ ⊢[PRAAx] isUnit q d a) (hb : Γ ⊢[PRAAx] isUnit q d b) :
    Γ ⊢[PRAAx] isUnit q d (relative q d a b) := mul_unit hq (inverse_unit ha) hb

theorem mul_relative (hq : Γ ⊢[PRAAx] le two q)
    (ha : Γ ⊢[PRAAx] isUnit q d a) (hb : Γ ⊢[PRAAx] lt b (size q d)) :
    Γ ⊢[PRAAx] mul q d a (relative q d a b) ≐ b :=
  (mul_assoc _ _ _ _ hq).eqSymm.eqTrans
    ((mul_congr _ _ ha.andE₂.andE₂.andE₁ (.eqRefl _)).eqTrans (identity_mul hq hb))

theorem relative_mul (hq : Γ ⊢[PRAAx] le two q)
    (ha : Γ ⊢[PRAAx] isUnit q d a) (hb : Γ ⊢[PRAAx] lt b (size q d)) :
    Γ ⊢[PRAAx] relative q d a (mul q d a b) ≐ b :=
  (mul_assoc _ _ _ _ hq).eqSymm.eqTrans
    ((mul_congr _ _ ha.andE₂.andE₂.andE₂ (.eqRefl _)).eqTrans (identity_mul hq hb))

theorem relative_act (v : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (ha : Γ ⊢[PRAAx] isUnit q d a) (hb : Γ ⊢[PRAAx] lt b (size q d)) :
    Γ ⊢[PRAAx] act q d a (act q d (relative q d a b) v) ≐ act q d b v := by
  refine (mul_act _ _ _ _ (le_trans Common.one_le_two hq)).eqSymm.eqTrans ?_
  ipra_rw [mul_relative hq ha hb] using [subst_act]

#print axioms mul_unit
#print axioms relative_unit
#print axioms relative_mul
#print axioms relative_act

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
