import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.MobiusBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaAmplitudes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPairExpansion
import IPRADerivations.Foundations.GapDecision
import IPRADerivations.Probability.RepresentedExpectation

/-! The two theta amplitudes for the modulus-one character are the constant
one and the original signed Möbius value. Entry `i` represents the positive
integer `i+1`, independently of the theta parity. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryAmplitudes

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq normSq_code)
open GaussianRationalHorner (represents)
open GaussianRationalMetric (bounded bounded_of_same_denominator)
open GaussianRationalReciprocal (qone subst_qone qone_bounded)
open RationalGaussianEmbedding (native embed_from_representation)
open RationalIntegerNormalization (normalize_preserves_value)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open LeanProofs.IPRA.Probability.RepresentedExpectation (ad_le_add)
open Mobius (muP muN mu_parts_le_one)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaPairExpansion (signedPoint subst_signedPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The complex coefficient sequence of the principal character modulo one. -/
def plainBody : PTm 2 := qone

/-- The original signed Möbius value, using the prime cutoff `d+1`. -/
def mobiusValue (d : PTm n) : PTm n := signedPoint (muP (succ d) d) (muN (succ d) d)

ipra_subst mobiusValue [subst_signedPoint, subst_ap2]

/-- The corresponding sequence for the Möbius-weighted theta series. -/
def mobiusBody : PTm 2 := mobiusValue (succ (var 0))

theorem plain_at (i x : PTm n) : inst2 plainBody i x = qone := by
  simp only [plainBody, inst2, subst_qone]

theorem mobius_at (i x : PTm n) : inst2 mobiusBody i x = mobiusValue (succ i) := by
  simp only [mobiusBody, inst2, subst_mobiusValue, PTm.subst_succ,
    Syn.subst_var, Matrix.cons_val_zero]

private theorem signed_represents (p q : PTm n) :
    Γ ⊢[PRAAx] represents (signedPoint p q) (native (⟨p, q⟩ : ZT n)) one :=
  embed_from_representation _ _ _ (normalize_preserves_value _ _ (le_refl one))

/-- The original Gaussian rational code has the signed Möbius numerator
and unit denominator. -/
theorem mobius_represents (d : PTm n) :
    Γ ⊢[PRAAx] represents (mobiusValue d)
      (native (⟨muP (succ d) d, muN (succ d) d⟩ : ZT n)) one :=
  signed_represents _ _

/-- A larger prime cutoff, as used in the finite divisor sums, gives exactly
the same normalized Möbius sample. -/
theorem mobius_cutoff (B d : PTm n) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (hB : Γ ⊢[PRAAx] le (succ d) B) :
    Γ ⊢[PRAAx] signedPoint (muP B d) (muN B d) ≐ mobiusValue d := by
  ipra_rcases (MobiusBounds.mu_bound hd hB) as ⟨hp, hn⟩
  unfold mobiusValue
  ipra_congr (signedPoint (var 0) (var 1) : PTm 2) with [hp, hn] using [subst_signedPoint]

private theorem signed_norm (p q : PTm n) :
    Γ ⊢[PRAAx] normSq (native (⟨p, q⟩ : ZT n)) ≐
      zabs (⟨p, q⟩ : ZT n) * zabs (⟨p, q⟩ : ZT n) := by
  apply deriveNat
  rw [native, normSq_code, zabs_sq]
  simp [ZT.toZ_ofNat, pow_two]

/-- An absolute bound on the signed numerator bounds the original
Gaussian rational point at unit denominator. -/
theorem signed_point_bounded (p q M : PTm n) (h : Γ ⊢[PRAAx] le (zabs (⟨p, q⟩ : ZT n)) M) :
    Γ ⊢[PRAAx] bounded (signedPoint p q) M one :=
  bounded_of_same_denominator (le_refl one) (signed_represents p q)
    (le_congr (signed_norm p q).eqSymm (.eqRefl _) (Common.mul_le_mul h h))

theorem mobius_bounded (d : PTm n) : Γ ⊢[PRAAx] bounded (mobiusValue d) one one := by
  have h := le_trans (ad_le_add (Γ := Γ) (muP (succ d) d) (muN (succ d) d))
    (mu_parts_le_one (succ d) d)
  exact signed_point_bounded _ _ _ h

theorem plain_unit_amplitudes (N x : PTm n) :
    Γ ⊢[PRAAx] unitAmplitudes plainBody N x := by
  unfold unitAmplitudes
  ipra_enter [_hi]
  rw [plain_at]
  exact qone_bounded

theorem mobius_unit_amplitudes (N x : PTm n) :
    Γ ⊢[PRAAx] unitAmplitudes mobiusBody N x := by
  unfold unitAmplitudes
  ipra_enter [_hi]
  rw [mobius_at]
  exact mobius_bounded _

#print axioms mobius_cutoff
#print axioms plain_unit_amplitudes
#print axioms mobius_unit_amplitudes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryAmplitudes
