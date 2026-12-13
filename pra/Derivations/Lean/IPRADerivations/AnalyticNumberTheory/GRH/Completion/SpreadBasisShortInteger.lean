import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionIntegerReading
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalReciprocal
import IPRADerivations.Foundations.GapDecision

/-! For an integral Gaussian code the rational norm controls exactly
the absolute value of its two normalized integer parts. No bound on
the code or on the transform that produced it enters the estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open ComplexLogarithmRemainder (normSq normSq_code)
open GaussianRationalL1 (raw_represents raw_den_positive)
open GaussianTranslatedNonconstant (recode recode_represents)
open GaussianRationalHorner (represents)
open GaussianRationalMetric (bounded bounded_to_cleared bounded_of_cleared)
open GaussianRationalReciprocal (bound_congr)
open RationalGaussianEmbedding (native embed_from_representation)
open SourceCoefficientReductionIntegerReading (integerPos integerNeg integral integer_parts_of_reading)
open SourceCoefficientReductionSignedScalar (signed code_numerator code_denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem signed_represents (p r : PTm n) :
    Γ ⊢[PRAAx] represents (signed p r) (native (⟨p, r⟩ : ZT n)) one := by
  refine embed_from_representation (RationalIntegerNormalization.integerCode ⟨p, r⟩) ⟨p, r⟩ one (ZT.derive ?_)
  simp [ZT.toZ_eq (code_numerator (Γ := Γ) ⟨p, r⟩), natEq (code_denominator (Γ := Γ) ⟨p, r⟩)]

private theorem native_square (z : ZT n) :
    Γ ⊢[PRAAx] normSq (native z) ≐ zabs z * zabs z := by
  apply deriveNat
  rw [native, normSq_code, zabs_sq]
  simp [ZT.toZ_ofNat, pow_two]

theorem signed_bound_abs (p r A B : PTm n) (hb : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] bounded (signed p r) A B) :
    Γ ⊢[PRAAx] le (B * zabs (⟨p, r⟩ : ZT n)) A := by
  have u := bounded_to_cleared (signed p r) (native ⟨p,r⟩) one A B (le_refl _) hb (signed_represents p r) h
  apply Common.le_of_sq_le
  exact le_congr ((congrMul (.eqRefl (B*B)) (native_square ⟨p,r⟩)).eqTrans (by ipra_ring))
    (by ipra_ring) u

theorem bounded_recode (z A B : PTm n) (hb : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] bounded z A B) : Γ ⊢[PRAAx] bounded (recode z) A B :=
  bounded_of_cleared _ _ _ _ _ (raw_den_positive z) hb (recode_represents z)
    (bounded_to_cleared _ _ _ _ _ (raw_den_positive z) hb (raw_represents z) h)

theorem parts_scaled (z A B : PTm n) (hb : Γ ⊢[PRAAx] le one B) (hz : Γ ⊢[PRAAx] integral z)
    (h : Γ ⊢[PRAAx] bounded z A B) :
    Γ ⊢[PRAAx] le (B * (integerPos z + integerNeg z)) A := by
  unfold integral at hz
  have u := integer_parts_of_reading z (integerPos z) (integerNeg z) hz
  have v := bound_congr hz (.eqRefl A) (.eqRefl B) (bounded_recode z A B hb h)
  exact le_congr (congrMul (.eqRefl _) (congrAdd u.andE₁ u.andE₂).eqSymm) (.eqRefl _)
    (signed_bound_abs (integerPos z) (integerNeg z) A B hb v)

theorem parts_bound (z A : PTm n) (hz : Γ ⊢[PRAAx] integral z) (h : Γ ⊢[PRAAx] bounded z A one) :
    Γ ⊢[PRAAx] le (integerPos z + integerNeg z) A :=
  le_congr (one_mul _) (.eqRefl _) (parts_scaled z A one (le_refl _) hz h)

#print axioms signed_bound_abs
#print axioms bounded_recode
#print axioms parts_scaled
#print axioms parts_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
