import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHorizontalSlope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSignedPhaseLinear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSnapshotWindow

/-! Encode the literal Fourier derivative as one signed rational row.
The absolute frequency and its sign cases recover the same canonical
complex slope used by the local phase linearization. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNativeSlope

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open ComplexLogarithmRemainder (code eval_re_code eval_im_code subst_code)
open GaussianFourierPhasePoint (point native)
open GaussianRationalHorner (ofGaussian ofGaussian_canonical ofGaussian_represents canonical_unique)
open GaussianGammaFiniteValueProperness (fraction_equal)
open GaussianRootAlgebra (equal_of_values re_neg im_neg)
open GaussianSineProductImaginaryLogDerivative (axisNumerator)
open TerminalVacuumJacobiHorizontalSlope (slope)
open TerminalVacuumJacobiSignedPhaseLinear (signed)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def signedSlope (h : PTm n) (f : ZT n) :=
  ofGaussian (code (ZT.ofNat zero) (ZT.ofNat (piNumerator h)*f)) (piDenominator h)

ipra_subst signedSlope [subst_code,ZT.subst_mul,ZT.subst_ofNat,
  TerminalVacuumJacobiSnapshotWindow.subst_piNumerator,TerminalVacuumJacobiSnapshotWindow.subst_piDenominator]

/-- The derivative program stores the signed integer directly. It
does not depend on a separate sign choice for the same frequency. -/
theorem slope_read (negative : Bool) (h A : PTm n) (f : ZT n)
    (hf : Γ ⊢[PRAAx] ZT.eq f (signed negative A)) :
    Γ ⊢[PRAAx] signedSlope h f ≐ slope negative h A := by
  have hB := (pi_guard (Γ := Γ) h).andE₁
  apply fraction_equal _ _ _ hB
  have e := ZT.toZ_eq hf
  apply equal_of_values
  · cases negative <;> simp [native,axisNumerator,re_neg,eval_re_code,ZT.toZ_ofNat]
  · cases negative <;>
      simp only [signed,Bool.false_eq_true,if_false,if_true,ZT.toZ_ofNat,ZT.toZ_neg] at e <;>
      simp only [native,Bool.false_eq_true,if_false,if_true,axisNumerator,im_neg,eval_im_code,
        ZT.toZ_mul,ZT.toZ_ofNat] <;>
      ipra_simps <;> linear_combination 𝔞(piNumerator h)*e

/-- Every literal signed frequency has its computed absolute value in
one of the two sign cases, including the zero edge. -/
theorem sign_cases (f : ZT n) :
    Γ ⊢[PRAAx] ZT.eq f (signed false (zabs f)) ⋎ ZT.eq f (signed true (zabs f)) := by
  refine .orE (le_total f.neg f.pos) ?_ ?_
  · have h : le f.neg f.pos :: Γ ⊢[PRAAx] le f.neg f.pos := Prf.hyp0
    have eq := eq_add_of_le h
    have z : le f.neg f.pos :: Γ ⊢[PRAAx] monus f.neg f.pos ≐ zero := h
    apply Prf.orI₁
    apply ZT.derive
    have read := natEq eq
    have none := natEq z
    let Δ := le f.neg f.pos :: Γ
    rw [show signed false (zabs f) = ZT.ofNat (zabs f) from rfl, ZT.toZ_ofNat]
    change Groth.ι (Q.mk Δ f.pos)-Groth.ι (Q.mk Δ f.neg) =
      Groth.ι (Q.mk Δ (monus f.pos f.neg+monus f.neg f.pos))
    ipra_simps
    linear_combination read-none
  · have h : le f.pos f.neg :: Γ ⊢[PRAAx] le f.pos f.neg := Prf.hyp0
    have eq := eq_add_of_le h
    have z : le f.pos f.neg :: Γ ⊢[PRAAx] monus f.pos f.neg ≐ zero := h
    apply Prf.orI₂
    apply ZT.derive
    have read := natEq eq
    have none := natEq z
    let Δ := le f.pos f.neg :: Γ
    rw [show signed true (zabs f) = -ZT.ofNat (zabs f) from rfl, ZT.toZ_neg, ZT.toZ_ofNat]
    change Groth.ι (Q.mk Δ f.pos)-Groth.ι (Q.mk Δ f.neg) =
      -(Groth.ι (Q.mk Δ (monus f.pos f.neg+monus f.neg f.pos)))
    ipra_simps
    linear_combination -read+none

#print axioms slope_read
#print axioms sign_cases

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNativeSlope
