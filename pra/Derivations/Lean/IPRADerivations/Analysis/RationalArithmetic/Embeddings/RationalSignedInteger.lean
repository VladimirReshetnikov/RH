import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.RationalArithmetic.RationalAlgebra
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFiniteSum

/-! # Signed integers and naturals as canonical rational codes

The two integer parts need not be reduced. Normalization at
denominator one agrees with the existing integer encoding. The natural
embedding preserves addition, multiplication and order. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSignedInteger

open_ipra
open RationalArithmetic (add multiply add_guard multiply_guard represents)
open RationalIntegerNormalization (integerCode integerCode_congr normalize normalize_integer
  normalize_preserves_value)
open RationalNormalForm (normalize_well_formed wellFormed)
open RationalArgmin (rationalLE)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalFiniteSum (canonical_equal term)
open LeanProofs.IPRA.IntOrder (zabs zabs_sq)
open RationalRepresentations (represents_multiply scalar_congr scalar_add_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem normalize_one (a : ZT n) : Γ ⊢[PRAAx] normalize a one ≐ integerCode a :=
  normalize_integer _ _ _ (le_refl _) (by ipra_lc)

theorem represents_one (a : ZT n) : Γ ⊢[PRAAx] represents (integerCode a) a one :=
  scalar_congr (normalize_one a) (ZT.derive rfl) (.eqRefl _)
    (normalize_preserves_value a one (le_refl _))

theorem code_of_value {x : PTm n} {a : ZT n}
    (wf : Γ ⊢[PRAAx] wellFormed x) (v : Γ ⊢[PRAAx] represents x a one) :
    Γ ⊢[PRAAx] x ≐ integerCode a := by
  have h : Γ ⊢[PRAAx] le one one := le_refl one
  exact (canonical_equal x _ a a one one wf (normalize_well_formed _ _ h) v
    (normalize_preserves_value _ _ h) h h (ZT.derive rfl)).eqTrans (normalize_one a)

theorem code_add (a b : ZT n) :
    Γ ⊢[PRAAx] add (integerCode a) (integerCode b) ≐ integerCode (a+b) :=
  code_of_value (add_guard _ _) (scalar_add_same _ _ _ _ _ (le_refl _)
    (represents_one a) (represents_one b))

theorem code_mul (a b : ZT n) :
    Γ ⊢[PRAAx] multiply (integerCode a) (integerCode b) ≐ integerCode (a*b) :=
  code_of_value (multiply_guard _ _)
    (scalar_congr (.eqRefl _) (ZT.derive rfl) (one_mul _)
      (represents_multiply _ _ _ _ _ _ (represents_one a) (represents_one b)))

/-- At unit denominator the normalized code depends only on the signed value. -/
theorem normalize_one_congr {a b : ZT n} (h : Γ ⊢[PRAAx] ZT.eq a b) :
    Γ ⊢[PRAAx] normalize a one ≐ normalize b one :=
  (normalize_one a).eqTrans ((integerCode_congr h).eqTrans (normalize_one b).eqSymm)

/-- Addition preserves the normalized presentation at denominator one. -/
theorem normalize_one_add (a b : ZT n) :
    Γ ⊢[PRAAx] add (normalize a one) (normalize b one) ≐ normalize (a+b) one :=
  (RationalAlgebra.add_congr (normalize_one a) (normalize_one b)).eqTrans
    ((code_add a b).eqTrans (normalize_one _).eqSymm)

/-- Multiplication preserves the normalized presentation at denominator one. -/
theorem normalize_one_mul (a b : ZT n) :
    Γ ⊢[PRAAx] multiply (normalize a one) (normalize b one) ≐ normalize (a*b) one :=
  (RationalAlgebra.multiply_congr (normalize_one a) (normalize_one b)).eqTrans
    ((code_mul a b).eqTrans (normalize_one _).eqSymm)

theorem code_dot {a b c d u : ZT n} (h : Γ ⊢[PRAAx] ZT.eq (a*c+b*d) u) :
    Γ ⊢[PRAAx] add (multiply (integerCode a) (integerCode c))
      (multiply (integerCode b) (integerCode d)) ≐ integerCode u :=
  (RationalAlgebra.add_congr (code_mul a c) (code_mul b d)).eqTrans
    ((code_add _ _).eqTrans (integerCode_congr h))

/-- A natural number as a rational code with unit denominator. -/
def natCode (a : PTm n) : PTm n := normalize (ZT.ofNat a) one

ipra_subst natCode

theorem natCode_represents (a : PTm n) : Γ ⊢[PRAAx] represents (natCode a) (ZT.ofNat a) one :=
  normalize_preserves_value _ _ (le_refl one)

theorem natCode_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] natCode a ≐ natCode b := by
  ipra_congr_app natCode [h]

theorem natCode_nonnegative (a : PTm n) :
    Γ ⊢[PRAAx] le (numeratorOf (natCode a)).neg (numeratorOf (natCode a)).pos := by
  refine le_of_eq_add (d := a * denominatorOf (natCode a)) ?_
  have e := ZT.toZ_eq (natCode_represents (Γ := Γ) a)
  simp only [ZT.toZ_mul, ZT.toZ_ofNat] at e
  ipra_lc [ZT.toZ] -e

theorem natCode_order (a b : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] rationalLE (natCode a) (natCode b) := by
  apply RationalArithmetic.order_of_representations _ _ _ _ _ _
    (natCode_represents a) (natCode_represents b) (le_refl one) (le_refl one)
  apply zle_of_toZ (monus b a)
  ipra_lc -natEq (eq_add_of_le h)

theorem natCode_add (a b : PTm n) : Γ ⊢[PRAAx] add (natCode a) (natCode b) ≐ natCode (a+b) :=
  (normalize_one_add (ZT.ofNat a) (ZT.ofNat b)).eqTrans
    (normalize_one_congr (b := ZT.ofNat (a+b)) (by ipra_lc))

theorem natCode_multiply (a b : PTm n) : Γ ⊢[PRAAx] multiply (natCode a) (natCode b) ≐ natCode (a*b) :=
  (normalize_one_mul (ZT.ofNat a) (ZT.ofNat b)).eqTrans
    (normalize_one_congr (b := ZT.ofNat (a*b)) (by ipra_lc))

theorem signed_square (a : ZT n) :
    Γ ⊢[PRAAx] multiply (normalize a one) (normalize a one) ≐ natCode (zabs a*zabs a) :=
  (normalize_one_mul a a).eqTrans (normalize_one_congr (b := ZT.ofNat (zabs a*zabs a))
    (ZT.derive (by rw [ZT.toZ_mul, ZT.toZ_ofNat, zabs_sq])))

/-- If each summand is the code of a natural number, the two finite sums agree literally. -/
theorem natural_sum (A B : PTm 2) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      term A (var 0) (Syn.shift x) ≐ natCode (inst2 B (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum A N x ≐ natCode (ap2 (sumF B) N y) := by
  ipra_qfind_upto N with (RationalFiniteSum.sum A (var 0) (Syn.shift x) ≐
    natCode (ap2 (sumF B) (var 0) (Syn.shift y)))
  · exact (RationalFiniteSum.sum_zero _ _).eqTrans
      ((normalize_one (ZT.natLit 0)).eqSymm.eqTrans (natCode_congr (sum_zero B y).eqSymm))
  · exact (RationalFiniteSum.sum_succ A (var 0) _).eqTrans
      ((RationalAlgebra.add_congr Prf.hyp1 (h.allOpen.wk2.impE Prf.hyp0)).eqTrans
        ((natCode_add _ _).eqTrans (natCode_congr (sum_succ' _ _ _).eqSymm)))

#print axioms code_dot
#print axioms natCode_order
#print axioms natural_sum

end LeanProofs.IPRA.Analysis.RationalSignedInteger
