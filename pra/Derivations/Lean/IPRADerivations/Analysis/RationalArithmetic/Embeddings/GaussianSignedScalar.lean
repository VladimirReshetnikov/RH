import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum

/-!
# The Gaussian scalar of a signed pair of natural numbers

The code `signed p q` embeds the integer p − q on the real axis.
The following identities hold for arbitrary terms in any context.

* `signed_congr`: two pairs with the same difference have the same scalar code;
* `signed_add`, `signed_mul`, `signed_neg`: the Gaussian sum, product and negative of such scalars
  are the scalars of the integer sum, product and negative, as equalities of codes;
* `signed_zero`, `signed_one`: the scalars of `0` and `1` are the Gaussian zero and one, and
  `signed_zero_ne_one` says that these are different codes;
* `signed_sum`: a Gaussian finite sum whose terms are scalars of signed pairs is the scalar of the
  pair of the two natural-number sums.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianSignedScalar

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qadd qmul canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qone qadd_congr)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
  (embed embed_canonical embed_congr embed_add embed_multiply embed_zero embed_one scalarZero scalarOne)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization
  (integerCode normalize_integer integerCode_congr)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (normalize_one code_mul code_add represents_one code_of_value)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (rational_cross rational_equal_of_embed)
open LeanProofs.IPRA.Analysis.RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The Gaussian scalar code of the integer `p - q`. -/
def signed (p q : PTm n) : PTm n := embed (integerCode (⟨p, q⟩ : ZT n))

ipra_subst signed [ZT.subst]

theorem signed_canonical (p q : PTm n) : Γ ⊢[PRAAx] canonical (signed p q) := embed_canonical _

/-- Two signed pairs with the same difference have the same scalar code. -/
theorem signed_congr {p q p' q' : PTm n} (h : Γ ⊢[PRAAx] p + q' ≐ p' + q) :
    Γ ⊢[PRAAx] signed p q ≐ signed p' q' :=
  embed_congr (integerCode_congr (a := (⟨p, q⟩ : ZT n)) (b := (⟨p', q'⟩ : ZT n)) h)

/-- Equal parts give equal scalar codes. -/
theorem signed_congr_parts {p q p' q' : PTm n} (hp : Γ ⊢[PRAAx] p ≐ p') (hq : Γ ⊢[PRAAx] q ≐ q') :
    Γ ⊢[PRAAx] signed p q ≐ signed p' q' :=
  signed_congr (congrAdd hp hq.eqSymm)

/-- The rational code of an integer has denominator one. -/
theorem code_denominator (a : ZT n) : Γ ⊢[PRAAx] denominatorOf (integerCode a) ≐ one :=
  congrSucc (snd_pair _ zero)

/-- The numerator of the rational code of an integer is that integer. -/
theorem code_numerator (a : ZT n) : Γ ⊢[PRAAx] ZT.eq (numeratorOf (integerCode a)) a :=
  ZT.derive (by
    simpa [natEq (code_denominator (Γ := Γ) a)] using (ZT.toZ_eq (represents_one (Γ := Γ) a)).symm)

/-- The rational code of an integer is its own canonical recoding. -/
theorem recode_code (a : ZT n) : Γ ⊢[PRAAx] RationalArithmetic.recode (integerCode a) ≐ integerCode a := by
  refine normalize_integer _ a _ (le_congr (.eqRefl _) (code_denominator a).eqSymm (le_refl one)) (ZT.derive ?_)
  simp [ZT.toZ_eq (code_numerator (Γ := Γ) a), natEq (code_denominator (Γ := Γ) a)]

/-- The Gaussian negative of an integer scalar is the scalar of the pair with exchanged parts. -/
theorem signed_neg (p q : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalMetric.qnegative (signed p q) ≐ signed q p :=
  (RationalGaussianEmbedding.embed_negative _).eqSymm.eqTrans (embed_congr
    (code_of_value (RationalArithmetic.negative_guard _)
      (RationalRepresentations.represents_negative _ _ _ (represents_one ⟨p, q⟩))))

/-- The Gaussian product of two integer scalars is the scalar of the integer product. -/
theorem signed_mul (p q p' q' : PTm n) :
    Γ ⊢[PRAAx] qmul (signed p q) (signed p' q') ≐ signed (p * p' + q * q') (p * q' + q * p') :=
  (embed_multiply _ _).eqSymm.eqTrans (embed_congr (code_mul ⟨p, q⟩ ⟨p', q'⟩))

/-- The Gaussian sum of two integer scalars is the scalar of the integer sum. -/
theorem signed_add (p q p' q' : PTm n) :
    Γ ⊢[PRAAx] qadd (signed p q) (signed p' q') ≐ signed (p + p') (q + q') :=
  (embed_add _ _).eqSymm.eqTrans (embed_congr (code_add ⟨p, q⟩ ⟨p', q'⟩))

/-- The scalar of the integer zero is the Gaussian zero. -/
theorem signed_zero : Γ ⊢[PRAAx] signed (zero : PTm n) zero ≐ qzero :=
  (embed_congr (normalize_one (ZT.ofNat zero))).eqSymm.eqTrans embed_zero

/-- The scalar of the integer one is the Gaussian one. -/
theorem signed_one : Γ ⊢[PRAAx] signed (one : PTm n) zero ≐ qone :=
  (embed_congr (normalize_one (ZT.ofNat one))).eqSymm.eqTrans embed_one

/-- A pair with equal parts has the Gaussian zero as its scalar. -/
theorem signed_of_equal {p q : PTm n} (h : Γ ⊢[PRAAx] p ≐ q) : Γ ⊢[PRAAx] signed p q ≐ qzero :=
  (signed_congr ((add_zero p).eqTrans (h.eqTrans (zero_add q).eqSymm))).eqTrans signed_zero

/-- A pair whose difference is one has the Gaussian one as its scalar. -/
theorem signed_of_succ {p q : PTm n} (h : Γ ⊢[PRAAx] p ≐ succ q) : Γ ⊢[PRAAx] signed p q ≐ qone :=
  (signed_congr ((add_zero p).eqTrans (h.eqTrans (by ipra_ring)))).eqTrans signed_one

/-- Two signed codes are equal only if the two differences agree. -/
theorem signed_balance {a b c d : PTm n} (h : Γ ⊢[PRAAx] signed a b ≐ signed c d) :
    Γ ⊢[PRAAx] a + d ≐ c + b := by
  let x : ZT n := ⟨a, b⟩
  let y : ZT n := ⟨c, d⟩
  have eq := rational_equal_of_embed (integerCode x) (integerCode y) h
  apply ZT.derive (u := x) (v := y)
  simpa [ZT.toZ_eq (code_numerator (Γ := Γ) x), ZT.toZ_eq (code_numerator (Γ := Γ) y),
    natEq (code_denominator (Γ := Γ) x), natEq (code_denominator (Γ := Γ) y)] using
    ZT.toZ_eq (rational_cross _ _ eq)

/-- The scalars of zero and one are different codes. -/
theorem signed_zero_ne_one : Γ ⊢[PRAAx] neg (signed (zero : PTm n) zero ≐ signed one zero) :=
  .impI (succ_ne_zero ((add_zero one).eqSymm.eqTrans
    ((signed_balance Prf.hyp0).eqSymm.eqTrans (add_zero zero))))

/-- A Gaussian finite sum whose terms below the bound are scalars of signed pairs is the scalar of
the pair of the two natural-number sums. The term hypothesis is a derivation under the index
binder. -/
theorem signed_sum (t p q : PTm 2) (m x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 t (var 0) (Syn.shift x) ≐
        signed (inst2 p (var 0) (Syn.shift y)) (inst2 q (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum t m x ≐
      signed (ap2 (sumF p) m y) (ap2 (sumF q) m y) := by
  ipra_qfind_upto m with (GaussianRationalFiniteSum.sum t (var 0) (Syn.shift x) ≐
      signed (ap2 (sumF p) (var 0) (Syn.shift y)) (ap2 (sumF q) (var 0) (Syn.shift y)))
  · exact (GaussianRationalFiniteSum.sum_zero t x).eqTrans
      (signed_of_equal ((sum_zero p y).eqTrans (sum_zero q y).eqSymm)).eqSymm
  · exact (GaussianRationalFiniteSum.sum_succ t (var 0) _).eqTrans
      ((qadd_congr Prf.hyp1 (.impE h.allOpen.wk.wk Prf.hyp0)).eqTrans
        ((signed_add _ _ _ _).eqTrans (signed_congr_parts (sum_succ' p (var 0) _).eqSymm (sum_succ' q (var 0) _).eqSymm)))

#print axioms signed_sum

end LeanProofs.IPRA.Analysis.GaussianSignedScalar

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSignedScalar
export LeanProofs.IPRA.Analysis.GaussianSignedScalar
  (signed subst_signed signed_canonical signed_congr signed_congr_parts code_numerator code_denominator
   recode_code signed_neg signed_mul signed_add signed_zero signed_one signed_of_equal signed_of_succ
   signed_zero_ne_one signed_sum)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSignedScalar
