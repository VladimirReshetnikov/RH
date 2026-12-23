import IPRADerivations.Algebra.PolynomialWords.IrreducibleSearch

/-!
# Lift the computed lower coefficients to the chosen precision

Each base-`p` digit is repacked as a residue in the target base.
For a target base at least `p` this preserves the natural coefficient.
The leading coefficient remains implicit.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicWordLift

open_ipra exports
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (code ev_curry code_lt rem_of_lt)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)

set_option autoImplicit false
set_option maxHeartbeats 310000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def liftBody : PTm 2 := digit (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem lift_body_at (p W i : PTm k) :
    Γ ⊢[PRAAx] inst2 liftBody i (pairT p W) ≐ digit p W i := by
  simp only [liftBody, inst2, subst_digit, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3) with [fst_pair p W, snd_pair p W, .eqRefl i]

/-- Repack the first `d` digits from base `p` in base `q`. -/
def liftMonicWord (p q d W : PTm k) : PTm k := code liftBody d q (pairT p W)

ipra_subst liftMonicWord [Foundations.FiniteSetExponential.code, subst_ap2, subst_pairT]

theorem lift_monic_word_lt (p q d W : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (liftMonicWord p q d W) (pw q d) :=
  code_lt liftBody (Common.pos_of_one_le hq) _ _

/-- The coefficient formula includes projection to a smaller base. -/
theorem lift_monic_word_digit_mod (p q d W i : PTm k) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] digit q (liftMonicWord p q d W) i ≐ rem (digit p W i) q :=
  (ev_curry liftBody (Common.pos_of_one_le hq) hi (pairT p W)).eqTrans
    (rem_of_eq (lift_body_at p W i))

/-- A live coefficient of the lifted word is exactly the original
natural digit, without choosing arbitrary lifts. -/
theorem lift_monic_word_digit_at (p q d W i : PTm k) (hp : Γ ⊢[PRAAx] le one p)
    (hpq : Γ ⊢[PRAAx] le p q) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] digit q (liftMonicWord p q d W) i ≐ digit p W i := by
  have hq := le_trans hp hpq
  exact (lift_monic_word_digit_mod p q d W i hq hi).eqTrans
    (rem_of_lt (Common.pos_of_one_le hq) (lt_of_lt_of_le
      (LeanProofs.IPRA.AnalyticNumberTheory.GRH.coef_lt p W i hp) hpq))

/-- The prescribed monic word at modulus `p^h` is the integer lift
of the least accepted degree-`d` word modulo `p`. -/
def prescribedMonicWord (p h d : PTm k) : PTm k :=
  liftMonicWord p (pw p h) d (firstMonicIrreducibleWord p d)

ipra_subst prescribedMonicWord [subst_liftMonicWord, subst_firstMonicIrreducibleWord]

/-- With positive precision, the prescribed monic relation has the
exact coefficient digits of the selected prime-field polynomial. -/
theorem prescribed_monic_word_digit_at (p h d i : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hh : Γ ⊢[PRAAx] le one h) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] digit (pw p h) (prescribedMonicWord p h d) i ≐
      digit p (firstMonicIrreducibleWord p d) i :=
  lift_monic_word_digit_at p (pw p h) d (firstMonicIrreducibleWord p d) i hp
    (le_base_pw hh) hi

/-- At the same radix, repacking preserves every bounded word. -/
theorem lift_monic_word_self (p d W : PTm k) (hp : Γ ⊢[PRAAx] le one p)
    (hW : Γ ⊢[PRAAx] lt W (pw p d)) :
    Γ ⊢[PRAAx] liftMonicWord p p d W ≐ W := by
  refine word_ext hp (lift_monic_word_lt p p d W hp) hW ?_
  simp only [Syn.shift,subst_liftMonicWord]
  exact lift_monic_word_digit_at _ _ _ _ _ (Order.shift_one_le hp).wk (le_refl _) .hyp0

/-- At precision one the tensor uses the original field word whenever
the irreducible search succeeds. -/
theorem prescribed_monic_word_one (p d : PTm k) (hp : Γ ⊢[PRAAx] le one p)
    (fit : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p d) (pw p d)) :
    Γ ⊢[PRAAx] prescribedMonicWord p one d ≐ firstMonicIrreducibleWord p d := by
  unfold prescribedMonicWord
  ipra_rw [pw_one p] using [subst_liftMonicWord]
  exact lift_monic_word_self p d _ hp fit

#print axioms lift_monic_word_digit_mod
#print axioms lift_monic_word_digit_at
#print axioms prescribed_monic_word_digit_at
#print axioms lift_monic_word_self
#print axioms prescribed_monic_word_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicWordLift
