import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalMetric
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding

/-! # A Gaussian radius test for a rational scalar

The norm inequality on an embedded rational is equivalent to a single
comparison of natural numbers. The given fraction may be unreduced. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.Analysis.RationalGaussianEmbedding

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open ComplexLogarithmRemainder (normSq normSq_code)
open GaussianRationalMetric (bounded bounded_to_cleared bounded_of_cleared)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q A B D : PTm n} {a : ZT n}

theorem native_square (a : ZT n) :
    Γ ⊢[PRAAx] normSq (native a) ≐ zabs a * zabs a := by
  apply deriveNat
  rw [native,normSq_code,zabs_sq]
  simp [ZT.toZ_ofNat,pow_two]

/-- A Gaussian point with a real numerator can be tested before normalization. -/
theorem bounded_native_iff (A : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] GaussianRationalHorner.represents q (native a) D) :
    Γ ⊢[PRAAx] Fm.iff (bounded q A B) (le (zabs a*B) (A*D)) := by
  have l : Γ ⊢[PRAAx] (B*B)*normSq (native a) ≐ (zabs a*B)*(zabs a*B) :=
    (congrMul (.eqRefl _) (native_square a)).eqTrans (by ipra_ring)
  have r : Γ ⊢[PRAAx] (A*A)*(D*D) ≐ (A*D)*(A*D) := by ipra_ring
  refine .andI (.impI ?_) (.impI ?_)
  · exact Common.le_of_sq_le (le_congr l.wk r.wk
      (bounded_to_cleared _ _ _ _ _ hD.wk hB.wk h.wk Prf.hyp0))
  · exact bounded_of_cleared _ _ _ _ _ hD.wk hB.wk h.wk
      (le_congr l.wk.eqSymm r.wk.eqSymm (Common.mul_le_mul Prf.hyp0 Prf.hyp0))

theorem bounded_fraction_iff (A : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] RationalArithmetic.represents q a D) :
    Γ ⊢[PRAAx] Fm.iff (bounded (embed q) A B) (le (zabs a*B) (A*D)) :=
  bounded_native_iff A hD hB (embed_from_representation _ _ _ h)

theorem bounded_embed_iff (q A : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] Fm.iff (bounded (embed q) A B) (le (zabs (numeratorOf q)*B) (A*denominatorOf q)) :=
  bounded_fraction_iff A (RationalArgmin.denominator_positive q) hB
    (RationalRepresentations.represents_self q)

/-- Any intermediate radius strictly below the final rate forces the
same strict inequality on the actual numerator and denominator. -/
theorem strict_bound {S T : PTm n} (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] RationalArithmetic.represents q a D)
    (b : Γ ⊢[PRAAx] bounded (embed q) A B) (gap : Γ ⊢[PRAAx] lt (A*T) (S*B)) :
    Γ ⊢[PRAAx] lt (zabs a*T) (S*D) := by
  have v := (bounded_fraction_iff _ hD hB h).iffMp b
  apply Order.lt_of_mul_lt_mul_right (c := B)
  have u := Order.mul_lt_mul_right hD gap
  exact lt_of_le_of_lt (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right T v))
    (lt_congr (.eqRefl (A*T*D)) (by ipra_ring) u)

theorem exact_bound (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] RationalArithmetic.represents q a D) :
    Γ ⊢[PRAAx] bounded (embed q) (zabs a) D :=
  (bounded_fraction_iff _ hD hD h).iffMpr (le_refl _)

#print axioms native_square
#print axioms bounded_native_iff
#print axioms strict_bound
#print axioms exact_bound
#print axioms bounded_fraction_iff
#print axioms bounded_embed_iff

end LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
