import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Trigonometry.Pi.GaussianPiRationalScale
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianExponentialImaginaryAxis

/-! The argument of the Fourier phase has zero real coordinate and the
literal signed imaginary coordinate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierPhasePoint

open_ipra
open ComplexLogarithmRemainder (eval_im_code eval_re_code normSq normSq_neg)
open GaussianExponentialImaginaryAxis (imaginary imaginary_of_code imaginary_negative imaginary_congr)
open GaussianRationalHorner (canonical_unique ofGaussian ofGaussian_canonical ofGaussian_represents
  qadd qadd_canonical qadd_represents represents_congr)
open GaussianRationalMetric (bounded bounded_iff qnegative qnegative_canonical qnegative_represents)
open GaussianRootAlgebra (equal_of_values im_add im_neg re_add re_neg)
open GaussianSineProductImaginaryLogDerivative (axisNumerator)
open GaussianSineProductImaginaryLogDerivativeTail (axis_norm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def native (negative : Bool) (A : PTm n) : PTm n :=
  if negative then ComplexLogarithmRemainder.neg (axisNumerator A) else axisNumerator A

def point (negative : Bool) (A B : PTm n) : PTm n := ofGaussian (native negative A) B

@[simp] theorem subst_native {m : ℕ} (σ : Fin n → PTm m) (s : Bool) (A : PTm n) :
    Syn.subst σ (native s A) = native s (Syn.subst σ A) := by
  cases s <;> simp [native, axisNumerator, ZT.ofNat, ZT.subst]

ipra_subst point [subst_native]

theorem point_add (s : Bool) (A B C : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] qadd (point s A B) (point s C B) ≐ point s (A+C) B := by
  have a := ofGaussian_represents (Γ := Γ) (native s A) B hB
  have b := ofGaussian_represents (Γ := Γ) (native s C) B hB
  have left := qadd_represents _ _ _ _ _ hB a b
  have right := ofGaussian_represents (Γ := Γ) (native s (A+C)) B hB
  apply canonical_unique _ _ _ B (qadd_canonical _ _) (ofGaussian_canonical _ _ hB) hB (hrv := right)
  apply represents_congr (.eqRefl _) (hAB := .eqRefl _) (h := left)
  cases s <;> apply equal_of_values <;>
    simp [native, re_add, im_add, re_neg, im_neg, axisNumerator, eval_re_code, eval_im_code, ZT.toZ_ofNat] <;> ring

theorem point_negate (A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] qnegative (point false A B) ≐ point true A B :=
  canonical_unique _ _ _ B (qnegative_canonical _) (ofGaussian_canonical _ _ hB) hB
    (qnegative_represents _ _ _ (ofGaussian_represents _ _ hB)) (ofGaussian_represents _ _ hB)

theorem point_imaginary (negative : Bool) (A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] imaginary (point negative A B) := by
  have forward : Γ ⊢[PRAAx] imaginary (point false A B) := imaginary_of_code (ZT.ofNat A) B hB
  cases negative
  · exact forward
  · exact imaginary_congr (point_negate A B hB) (imaginary_negative _ forward)

private theorem native_norm (s : Bool) (A : PTm n) : Γ ⊢[PRAAx] normSq (native s A) ≐ A*A := by
  cases s
  · exact axis_norm A
  · exact (normSq_neg (axisNumerator A)).eqTrans (axis_norm A)

theorem point_bound (s : Bool) (A B C D : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le (D*A) (C*B)) :
    Γ ⊢[PRAAx] bounded (point s A B) C D := by
  have sq := Common.mul_le_mul h h
  have e : Γ ⊢[PRAAx] (D*A)*(D*A) ≐ (D*D)*normSq (native s A) :=
    (show Γ ⊢[PRAAx] (D*A)*(D*A) ≐ (D*D)*(A*A) by ipra_ring).eqTrans
      (congrMul (.eqRefl _) (native_norm s A).eqSymm)
  exact (bounded_iff _ _ _ _ _ hB hD (ofGaussian_represents _ _ hB)).iffMpr
    (le_congr e (by ipra_ring) sq)

#print axioms point_imaginary
#print axioms point_add
#print axioms point_bound

end LeanProofs.IPRA.Analysis.GaussianFourierPhasePoint
