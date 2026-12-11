import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenModeDecay

/-! The even reciprocal kernel includes its actual zero mode. The
two orientations of each positive frequency use the native modular
phase observations without replacing either by a conjugate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenDualKernel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qmul qadd)
open TwistThetaEvenModeDecay (phaseSum subst_phaseSum)
open TwistThetaGaussianParityVariation (sample subst_sample)
open TwistThetaOrdinaryDualKernel (data subst_data)
open TwistThetaPeriodizedFourierFold (mode subst_mode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def summand : PTm 8 :=
  let j := succ (var 0)
  qmul (phaseSum (var 2) (var 3) (var 1) j)
    (sample (j*var 5) (var 2*var 4) zero (var 7) (var 6))

def body : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 6 (var 1))) summand

def center (P l a U q z : PTm n) : PTm n := qmul (mode l P zero a) (sample zero (P*U) zero z q)
ipra_subst center [subst_mode, subst_sample]

def kernel (P l a N U V q z : PTm n) : PTm n :=
  qadd (center P l a U q z) (sum body N (pairT a (data P l U V q z)))
ipra_subst kernel [subst_center, subst_sum, subst_data]

theorem body_at (P l a i U V q z : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (pairT a (data P l U V q z)) ≐
      qmul (phaseSum P l a (succ i)) (sample (succ i*V) (P*U) zero z q) := by
  simpa [inst2, body, summand, data, pairVector, subst_phaseSum, subst_sample] using
    subst_pairVector_eq (Γ := Γ) summand i ![a,P,l,U,V,q,z]

#print axioms body_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenDualKernel
