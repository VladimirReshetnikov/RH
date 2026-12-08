import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalIntegralCoefficientCertificate
import IPRADerivations.Analysis.RationalArithmetic.Fibers.GaussianRationalCurveFibers

/-!
# The Gaussian scalar of a signed pair of natural numbers

The integral certificate reads a witness cell `z` as the Gaussian scalar
`TerminalIntegralCoefficientCertificate.integerScalar z`, the real-axis embedding of the integer
`fstT z - sndT z`. This module writes that scalar with the two parts as separate terms,
`signed p q` for the integer `p - q`, and proves that it is a ring homomorphism into the Gaussian
scalar codes, for arbitrary terms in an arbitrary context:

* `signed_congr`: two pairs with the same difference have the same scalar code;
* `signed_add`, `signed_mul`, `signed_neg`: the Gaussian sum, product and negative of such scalars
  are the scalars of the integer sum, product and negative, as equalities of codes;
* `signed_zero`, `signed_one`: the scalars of `0` and `1` are the Gaussian zero and one, and
  `signed_zero_ne_one` says that these are different codes;
* `signed_sum`: a Gaussian finite sum whose terms are scalars of signed pairs is the scalar of the
  pair of the two natural-number sums.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSignedScalar

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qadd qmul canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
  (embed subst_embed embed_canonical embed_congr embed_add embed_multiply embed_zero embed_one scalarZero scalarOne)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization
  (integerCode subst_integerCode positivePart negativePart parts_value normalize_integer integerCode_congr)
open LeanProofs.IPRA.Analysis.RationalSupMetric (numeratorOf denominatorOf)
open TerminalIntegralCoefficientCertificate (integerScalar)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The Gaussian scalar code of the integer `p - q`. -/
def signed (p q : PTm n) : PTm n := embed (integerCode (⟨p, q⟩ : ZT n))

ipra_subst signed [subst_embed, subst_integerCode, ZT.subst]

/-- The scalar read by the certificate from a cell is the scalar of its two parts. -/
theorem integer_scalar_eq (z : PTm n) : integerScalar z = signed (fstT z) (sndT z) := rfl

theorem signed_canonical (p q : PTm n) : Γ ⊢[PRAAx] canonical (signed p q) := embed_canonical _

/-- Two signed pairs with the same difference have the same scalar code. -/
theorem signed_congr {p q p' q' : PTm n} (h : Γ ⊢[PRAAx] p + q' ≐ p' + q) :
    Γ ⊢[PRAAx] signed p q ≐ signed p' q' :=
  embed_congr (integerCode_congr (a := (⟨p, q⟩ : ZT n)) (b := (⟨p', q'⟩ : ZT n)) h)

/-- Equal parts give equal scalar codes. -/
theorem signed_congr_parts {p q p' q' : PTm n} (hp : Γ ⊢[PRAAx] p ≐ p') (hq : Γ ⊢[PRAAx] q ≐ q') :
    Γ ⊢[PRAAx] signed p q ≐ signed p' q' :=
  signed_congr (congrAdd hp hq.eqSymm)

/-- The numerator of the rational code of an integer is that integer. -/
theorem code_numerator (a : ZT n) : Γ ⊢[PRAAx] ZT.eq (numeratorOf (integerCode a)) a := by
  apply ZT.derive
  have p := natEq ((congrFst (fst_pair (Γ := Γ) (pairT (positivePart a) (negativePart a)) zero)).eqTrans
    (fst_pair _ _))
  have q := natEq ((congrSnd (fst_pair (Γ := Γ) (pairT (positivePart a) (negativePart a)) zero)).eqTrans
    (snd_pair _ _))
  have v := ZT.toZ_eq (parts_value (Γ := Γ) a)
  simp only [numeratorOf, integerCode, ZT.toZ] at v ⊢
  rw [p, q]
  exact v

/-- The rational code of an integer has denominator one. -/
theorem code_denominator (a : ZT n) : Γ ⊢[PRAAx] denominatorOf (integerCode a) ≐ one :=
  congrSucc (snd_pair _ zero)

/-- The rational code of an integer is its own canonical recoding. -/
theorem recode_code (a : ZT n) : Γ ⊢[PRAAx] RationalArithmetic.recode (integerCode a) ≐ integerCode a := by
  refine normalize_integer _ _ _ (le_congr (.eqRefl _) (code_denominator a).eqSymm (le_refl one)) ?_
  apply ZT.derive
  have ha := ZT.toZ_eq (code_numerator (Γ := Γ) a)
  have da := natEq (code_denominator (Γ := Γ) a)
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, ha, da, Q.mk_one, map_one]
  ring

private theorem multiply_codes (a b : ZT n) :
    Γ ⊢[PRAAx] RationalArithmetic.multiply (integerCode a) (integerCode b) ≐ integerCode (a * b) := by
  refine normalize_integer _ _ _ (RationalArithmetic.product_denominator_positive _ _) ?_
  apply ZT.derive
  have ha := ZT.toZ_eq (code_numerator (Γ := Γ) a)
  have hb := ZT.toZ_eq (code_numerator (Γ := Γ) b)
  have da := natEq (code_denominator (Γ := Γ) a)
  have db := natEq (code_denominator (Γ := Γ) b)
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, RationalArithmetic.productDenominator, Q.mk_mul, map_mul, ha, hb, da, db,
    Q.mk_one, map_one]
  ring

private theorem add_codes (a b : ZT n) :
    Γ ⊢[PRAAx] RationalArithmetic.add (integerCode a) (integerCode b) ≐ integerCode (a + b) := by
  refine normalize_integer _ _ _ (RationalArithmetic.product_denominator_positive _ _) ?_
  apply ZT.derive
  have ha := ZT.toZ_eq (code_numerator (Γ := Γ) a)
  have hb := ZT.toZ_eq (code_numerator (Γ := Γ) b)
  have da := natEq (code_denominator (Γ := Γ) a)
  have db := natEq (code_denominator (Γ := Γ) b)
  simp only [ZT.toZ_mul, ZT.toZ_add, ZT.toZ_ofNat, RationalArithmetic.productDenominator,
    RationalArithmetic.addNumerator, Q.mk_mul, map_mul, ha, hb, da, db, Q.mk_one, map_one]
  ring

private theorem negative_code (a : ZT n) :
    Γ ⊢[PRAAx] RationalArithmetic.negative (integerCode a) ≐ integerCode (-a) := by
  refine normalize_integer _ _ _ (le_congr (.eqRefl _) (code_denominator a).eqSymm (le_refl one)) ?_
  apply ZT.derive
  have ha := ZT.toZ_eq (code_numerator (Γ := Γ) a)
  have da := natEq (code_denominator (Γ := Γ) a)
  simp only [ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat, ha, da, Q.mk_one, map_one]
  ring

/-- The Gaussian negative of an integer scalar is the scalar of the pair with exchanged parts. -/
theorem signed_neg (p q : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalMetric.qnegative (signed p q) ≐ signed q p :=
  (RationalGaussianEmbedding.embed_negative _).eqSymm.eqTrans (embed_congr (negative_code ⟨p, q⟩))

/-- The Gaussian product of two integer scalars is the scalar of the integer product. -/
theorem signed_mul (p q p' q' : PTm n) :
    Γ ⊢[PRAAx] qmul (signed p q) (signed p' q') ≐ signed (p * p' + q * q') (p * q' + q * p') :=
  (embed_multiply _ _).eqSymm.eqTrans (embed_congr (multiply_codes ⟨p, q⟩ ⟨p', q'⟩))

/-- The Gaussian sum of two integer scalars is the scalar of the integer sum. -/
theorem signed_add (p q p' q' : PTm n) :
    Γ ⊢[PRAAx] qadd (signed p q) (signed p' q') ≐ signed (p + p') (q + q') :=
  (embed_add _ _).eqSymm.eqTrans (embed_congr (add_codes ⟨p, q⟩ ⟨p', q'⟩))

/-- The scalar of the integer zero is the Gaussian zero. -/
theorem signed_zero : Γ ⊢[PRAAx] signed (zero : PTm n) zero ≐ qzero := by
  have code : Γ ⊢[PRAAx] (scalarZero : PTm n) ≐ integerCode (ZT.ofNat zero) :=
    normalize_integer _ _ _ (le_refl one) (by apply ZT.derive; simp [ZT.toZ_mul])
  exact (embed_congr code).eqSymm.eqTrans embed_zero

/-- The scalar of the integer one is the Gaussian one. -/
theorem signed_one : Γ ⊢[PRAAx] signed (one : PTm n) zero ≐ qone := by
  have code : Γ ⊢[PRAAx] (scalarOne : PTm n) ≐ integerCode (ZT.ofNat one) :=
    normalize_integer _ _ _ (le_refl one) (by apply ZT.derive; simp [ZT.toZ_mul])
  exact (embed_congr code).eqSymm.eqTrans embed_one

/-- A pair with equal parts has the Gaussian zero as its scalar. -/
theorem signed_of_equal {p q : PTm n} (h : Γ ⊢[PRAAx] p ≐ q) : Γ ⊢[PRAAx] signed p q ≐ qzero :=
  (signed_congr ((add_zero p).eqTrans (h.eqTrans (zero_add q).eqSymm))).eqTrans signed_zero

/-- A pair whose difference is one has the Gaussian one as its scalar. -/
theorem signed_of_succ {p q : PTm n} (h : Γ ⊢[PRAAx] p ≐ succ q) : Γ ⊢[PRAAx] signed p q ≐ qone :=
  (signed_congr ((add_zero p).eqTrans (h.eqTrans (by ipra_ring)))).eqTrans signed_one

/-- The scalars of zero and one are different codes. -/
theorem signed_zero_ne_one : Γ ⊢[PRAAx] neg (signed (zero : PTm n) zero ≐ signed one zero) :=
  .impI (.impE GaussianRationalCurveFibers.gaussian_one_nonzero
    (signed_one.wk.eqSymm.eqTrans (Prf.hyp0.eqSymm.eqTrans signed_zero.wk)))

/-- A Gaussian finite sum whose terms below the bound are scalars of signed pairs is the scalar of
the pair of the two natural-number sums. The term hypothesis is a derivation under the index
binder. -/
theorem signed_sum (t p q : PTm 2) (m x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 t (var 0) (Syn.shift x) ≐
        signed (inst2 p (var 0) (Syn.shift y)) (inst2 q (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum t m x ≐
      signed (ap2 (sumF p) m y) (ap2 (sumF q) m y) := by
  let P : Fm PTm (n + 1) := GaussianRationalFiniteSum.sum t (var 0) (Syn.shift x) ≐
    signed (ap2 (sumF p) (var 0) (Syn.shift y)) (ap2 (sumF q) (var 0) (Syn.shift y))
  have atBound : Γ ⊢[PRAAx] P.subst (Syn.inst m) := by
    refine qfIndUpTo m trivial ?_ ?_
    · have base : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum t zero x ≐
          signed (ap2 (sumF p) zero y) (ap2 (sumF q) zero y) :=
        (GaussianRationalFiniteSum.sum_zero t x).eqTrans
          (signed_of_equal ((sum_zero p y).eqTrans (sum_zero q y).eqSymm)).eqSymm
      simpa [P, subst_signed, GaussianRationalFiniteSum.subst_sum] using base
    · simp only [P, Fm.subst_eq, subst_signed, GaussianRationalFiniteSum.subst_sum, subst_ap2,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ((GaussianRationalFiniteSum.sum_succ t (var 0) _).eqTrans ?_)
      refine (qadd_congr Prf.hyp1 (.impE h.allOpen.wk.wk Prf.hyp0)).eqTrans ((signed_add _ _ _ _).eqTrans ?_)
      exact signed_congr_parts (sum_succ' p (var 0) _).eqSymm (sum_succ' q (var 0) _).eqSymm
  simpa [P, subst_signed, GaussianRationalFiniteSum.subst_sum] using atBound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSignedScalar
