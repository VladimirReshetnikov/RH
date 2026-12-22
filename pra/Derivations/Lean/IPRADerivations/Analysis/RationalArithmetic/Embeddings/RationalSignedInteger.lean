import IPRADerivations.Analysis.RationalArithmetic.RationalAlgebra
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFiniteSum
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHorner

/-! # Exact addition and multiplication of signed integer codes

The two integer parts need not be reduced. Normalization at
denominator one agrees with the existing integer encoding. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSignedInteger

open_ipra
open RationalArithmetic (add multiply add_guard multiply_guard represents)
open RationalIntegerNormalization (integerCode integerCode_congr normalize normalize_integer
  normalize_preserves_value)
open RationalNormalForm (normalize_well_formed wellFormed)
open RationalFiniteSum (canonical_equal)
open RationalRepresentations (represents_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem normalize_one (a : ZT n) : Γ ⊢[PRAAx] normalize a one ≐ integerCode a :=
  normalize_integer _ _ _ (le_refl _) (by ipra_lc)

theorem represents_one (a : ZT n) : Γ ⊢[PRAAx] represents (integerCode a) a one :=
  GaussianRationalHorner.scalar_congr (normalize_one a) (ZT.derive rfl) (.eqRefl _)
    (normalize_preserves_value a one (le_refl _))

theorem code_of_value {x : PTm n} {a : ZT n}
    (wf : Γ ⊢[PRAAx] wellFormed x) (v : Γ ⊢[PRAAx] represents x a one) :
    Γ ⊢[PRAAx] x ≐ integerCode a := by
  have h : Γ ⊢[PRAAx] le one one := le_refl one
  exact (canonical_equal x _ a a one one wf (normalize_well_formed _ _ h) v
    (normalize_preserves_value _ _ h) h h (ZT.derive rfl)).eqTrans (normalize_one a)

theorem code_add (a b : ZT n) :
    Γ ⊢[PRAAx] add (integerCode a) (integerCode b) ≐ integerCode (a+b) :=
  code_of_value (add_guard _ _) (GaussianRationalHorner.scalar_add_same _ _ _ _ _ (le_refl _)
    (represents_one a) (represents_one b))

theorem code_mul (a b : ZT n) :
    Γ ⊢[PRAAx] multiply (integerCode a) (integerCode b) ≐ integerCode (a*b) :=
  code_of_value (multiply_guard _ _)
    (GaussianRationalHorner.scalar_congr (.eqRefl _) (ZT.derive rfl) (one_mul _)
      (represents_multiply _ _ _ _ _ _ (represents_one a) (represents_one b)))

/-- At unit denominator the normalized code depends only on the signed value. -/
theorem normalize_one_congr {a b : ZT n} (h : Γ ⊢[PRAAx] ZT.eq a b) :
    Γ ⊢[PRAAx] normalize a one ≐ normalize b one :=
  (normalize_one a).eqTrans ((integerCode_congr h).eqTrans (normalize_one b).eqSymm)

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

#print axioms code_dot

end LeanProofs.IPRA.Analysis.RationalSignedInteger
