import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalMultiples
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianSignedScalar

/-! Embed the signed difference of two natural terms as a real Gaussian
rational with denominator one. Its magnitude is the absolute difference. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianSignedPoint

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zabs_sq)
open ComplexLogarithmRemainder (normSq normSq_code)
open GaussianRationalHorner (qzero qadd qmul represents ofGaussian ofGaussian_canonical
  ofGaussian_represents canonical_unique)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qsub_congr)
open GaussianSignedScalar
  renaming signed → integerScalar, signed_mul → integerScalar_mul, signed_sum → integerScalar_sum
open GaussianRationalMetric (qnegative qsub bounded bounded_of_same_denominator)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalGaussianEmbedding (embed subst_embed embed_congr native
  embed_from_representation embed_canonical embed_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The real Gaussian rational with value `p − q`. -/
def signedPoint (p q : PTm n) : PTm n := embed (normalize (⟨p, q⟩ : ZT n) one)

ipra_subst signedPoint [ZT.subst]

/-- Normalization at denominator one gives the integer scalar code. -/
theorem signed_point_code (p q : PTm n) : Γ ⊢[PRAAx] signedPoint p q ≐ integerScalar p q :=
  embed_congr (RationalSignedInteger.normalize_one ⟨p, q⟩)

/-- Equal differences give equal Gaussian codes even for unreduced pairs. -/
theorem signed_cross {a b c d : PTm n} (h : Γ ⊢[PRAAx] a+d ≐ c+b) :
    Γ ⊢[PRAAx] signedPoint a b ≐ signedPoint c d :=
  embed_congr (RationalSignedInteger.normalize_one_congr (a := ⟨a,b⟩) (b := ⟨c,d⟩) h)

theorem signed_congr_parts {a b c d : PTm n} (hp : Γ ⊢[PRAAx] a ≐ c) (hm : Γ ⊢[PRAAx] b ≐ d) :
    Γ ⊢[PRAAx] signedPoint a b ≐ signedPoint c d :=
  signed_cross (congrAdd hp hm.eqSymm)

theorem signed_zero {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] signedPoint a b ≐ qzero :=
  (signed_point_code a b).eqTrans (GaussianSignedScalar.signed_of_equal h)

theorem signed_neg (a b : PTm n) :
    Γ ⊢[PRAAx] qnegative (signedPoint a b) ≐ signedPoint b a :=
  (RationalGaussianEmbedding.negative_congr (signed_point_code a b)).eqTrans
    ((GaussianSignedScalar.signed_neg a b).eqTrans (signed_point_code b a).eqSymm)

/-- The two middle terms cancel in `(a − b) + (b − c)`. -/
theorem signed_add_cancel (a b c : PTm n) :
    Γ ⊢[PRAAx] qadd (signedPoint a b) (signedPoint b c) ≐ signedPoint a c :=
  (qadd_congr (signed_point_code a b) (signed_point_code b c)).eqTrans
    ((GaussianSignedScalar.signed_add a b b c).eqTrans
      ((GaussianSignedScalar.signed_congr (add_assoc a b c)).eqTrans (signed_point_code a c).eqSymm))

theorem signed_difference (a b : PTm n) :
    Γ ⊢[PRAAx] signedPoint a b ≐ qsub (signedPoint a zero) (signedPoint b zero) :=
  (signed_add_cancel a zero b).eqSymm.eqTrans (qadd_congr (.eqRefl _) (signed_neg b zero).eqSymm)

theorem signed_mul (p q u v : PTm n) :
    Γ ⊢[PRAAx] qmul (signedPoint p q) (signedPoint u v) ≐
      signedPoint (p*u+q*v) (p*v+q*u) :=
  (qmul_congr (signed_point_code p q) (signed_point_code u v)).eqTrans
    ((integerScalar_mul p q u v).eqTrans (signed_point_code _ _).eqSymm)

/-- The signed code squares to one when the positive and negative parts
of its product are one and zero. -/
theorem signed_square_one {a b : PTm n}
    (h : Γ ⊢[PRAAx] (a*a+b*b ≐ one) ⋏ (a*b+b*a ≐ zero)) :
    Γ ⊢[PRAAx] qmul (signedPoint a b) (signedPoint a b) ≐ qone :=
  (signed_mul a b a b).eqTrans
    ((signed_congr_parts h.andE₁ h.andE₂).eqTrans RationalGaussianEmbedding.embed_one)

theorem signed_at (p q : PTm 2) (i x : PTm n) :
    inst2 (signedPoint p q) i x = signedPoint (inst2 p i x) (inst2 q i x) := by
  simp only [inst2, subst_signedPoint]

/-- Summing literal signed Gaussian points retains the separate exact
natural sums of the positive and negative parts. -/
theorem signed_prefix (p q : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (signedPoint p q) N x ≐
      signedPoint (ap2 (sumF p) N x) (ap2 (sumF q) N x) := by
  refine (integerScalar_sum (signedPoint p q) p q N x x (.allI (.impI ?_))).eqTrans (signed_point_code _ _).eqSymm
  rw [signed_at]
  exact signed_point_code _ _

theorem signed_represents (p q : PTm n) :
    Γ ⊢[PRAAx] represents (signedPoint p q) (native (⟨p, q⟩ : ZT n)) one :=
  embed_from_representation _ _ _ (normalize_preserves_value _ _ (le_refl one))

theorem signed_negative_one : Γ ⊢[PRAAx] (signedPoint zero one : PTm n) ≐ qnegative qone :=
  (signed_neg one zero).eqSymm.eqTrans
    (RationalGaussianEmbedding.negative_congr RationalGaussianEmbedding.embed_one)

theorem natural_as_signed (a : PTm n) : Γ ⊢[PRAAx] ofGaussian (native (ZT.ofNat a)) one ≐ signedPoint a zero :=
  canonical_unique _ _ (native (ZT.ofNat a)) one (ofGaussian_canonical _ _ (le_refl one))
    (embed_canonical _) (le_refl one) (ofGaussian_represents _ _ (le_refl one))
    (signed_represents a zero)

theorem signed_as_difference (a b : PTm n) :
    Γ ⊢[PRAAx] signedPoint a b ≐
      qsub (ofGaussian (native (ZT.ofNat a)) one) (ofGaussian (native (ZT.ofNat b)) one) :=
  (signed_difference a b).eqTrans
    (qsub_congr (natural_as_signed a).eqSymm (natural_as_signed b).eqSymm)

/-- A nonnegative signed point is the corresponding multiple of the Gaussian unit. -/
theorem signed_natural (a : PTm n) :
    Γ ⊢[PRAAx] signedPoint a zero ≐ GaussianRationalNaturalScale.naturalPoint a :=
  (signed_point_code a zero).eqTrans (GaussianNaturalMultiples.signed_natural a)

/-- Adding the unit back to `a − 1` gives the natural multiple of the Gaussian unit. -/
theorem signed_add_one (a : PTm n) :
    Γ ⊢[PRAAx] qadd (signedPoint a one) qone ≐ GaussianRationalNaturalScale.naturalPoint a :=
  (qadd_congr (.eqRefl (signedPoint a one)) embed_one.eqSymm).eqTrans
    ((signed_add_cancel a one zero).eqTrans (signed_natural a))

theorem normSq_native (z : ZT n) :
    Γ ⊢[PRAAx] normSq (native z) ≐ zabs z * zabs z := by
  apply deriveNat
  rw [native, normSq_code, zabs_sq]
  simp [ZT.toZ_ofNat, pow_two]

/-- An absolute bound on the signed numerator bounds the original
Gaussian rational point at unit denominator. -/
theorem signed_point_bounded (p q M : PTm n) (h : Γ ⊢[PRAAx] le (zabs (⟨p, q⟩ : ZT n)) M) :
    Γ ⊢[PRAAx] bounded (signedPoint p q) M one :=
  bounded_of_same_denominator (le_refl one) (signed_represents p q)
    (le_congr (normSq_native ⟨p, q⟩).eqSymm (.eqRefl _) (Common.mul_le_mul h h))

theorem signed_point_bound (p q : PTm n) :
    Γ ⊢[PRAAx] bounded (signedPoint p q) (Common.ad p q) one :=
  signed_point_bounded p q _ (le_refl _)

theorem signed_point_bounded_of_add {p q M : PTm n} (h : Γ ⊢[PRAAx] le (p + q) M) :
    Γ ⊢[PRAAx] bounded (signedPoint p q) M one :=
  signed_point_bounded p q _ (le_trans
    (Foundations.NaturalDistance.absd_le (a := p) (b := q) (c := p + q)
      (le_trans (le_add_right p q) (le_add_left _ q))
      (le_trans (le_add_left q p) (le_add_left _ p))) h)

end LeanProofs.IPRA.Analysis.GaussianSignedPoint
