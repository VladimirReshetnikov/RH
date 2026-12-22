import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding

/-! Embed the signed difference of two natural terms as a real Gaussian
rational with denominator one. Its magnitude is the absolute difference. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianSignedPoint

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zabs_sq)
open ComplexLogarithmRemainder (normSq normSq_code)
open GaussianRationalHorner (qmul represents)
open GaussianRationalMetric (bounded bounded_of_same_denominator)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalGaussianEmbedding (embed subst_embed embed_congr embed_multiply native
  embed_from_representation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The real Gaussian rational with value `p − q`. -/
def signedPoint (p q : PTm n) : PTm n := embed (normalize (⟨p, q⟩ : ZT n) one)

ipra_subst signedPoint [ZT.subst]

theorem signed_mul (p q u v : PTm n) :
    Γ ⊢[PRAAx] qmul (signedPoint p q) (signedPoint u v) ≐
      signedPoint (p*u+q*v) (p*v+q*u) := by
  unfold signedPoint
  refine (embed_multiply _ _).eqSymm.eqTrans (embed_congr ?_)
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.multiply_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
    (RationalRepresentations.represents_multiply _ _ _ _ _ _
      (normalize_preserves_value _ _ (le_refl one)) (normalize_preserves_value _ _ (le_refl one)))
    (normalize_preserves_value _ _ (le_refl one)) (by ipra_le 0) (le_refl one) ?_
  apply ZT.derive
  simp
  exact (ZT.toZ_mul (Γ := Γ) ⟨p, q⟩ ⟨u, v⟩).symm

theorem signed_represents (p q : PTm n) :
    Γ ⊢[PRAAx] represents (signedPoint p q) (native (⟨p, q⟩ : ZT n)) one :=
  embed_from_representation _ _ _ (normalize_preserves_value _ _ (le_refl one))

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
