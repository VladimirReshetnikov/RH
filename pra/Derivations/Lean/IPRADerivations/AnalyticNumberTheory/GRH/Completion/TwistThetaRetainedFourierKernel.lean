import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedFourierSynthesis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenDualKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDualKernel

/-! Read back the even and odd Gaussian kernels against the common
signed synthesis, with the odd orientation accounted for exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedFourierKernel

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootObservation (rootSample)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianInverseBinomialRows (pairAddBody)
open GaussianRationalFiniteSum (sum multiplyBody)
open GaussianRationalHorner (qadd qmul qzero ofGaussian_canonical)
open GaussianRationalMatrixFiniteSums (negative_as_minusOne)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalPowerAlgebra (power_one)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open QSumTactics (qsum_compile_add qsum_compile_mul_left qsum_compile_neg qsum_read_add
  qsum_read_mul_left qsum_read_neg)
open TwistThetaBilateralDualPrefix (negativeFrequency negative_frequency_at)
open TwistThetaDualClassFold (positiveFrequency positive_frequency_at gaussianBody gaussian_at_parameter)
open TwistThetaFiniteFourierFubini (phaseBody phaseSum phase_at)
open TwistThetaGaussianParityVariation renaming sample → weight
open TwistThetaNativeClassParity (negativeIndex)
open TwistThetaNativeParitySign (paritySign subst_paritySign)
open TwistThetaOriginalCoefficients (originalData subst_originalData)
open TwistThetaRetainedFourierSynthesis (center kernel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rowArgs (P l a U V j p payload z : PTm n) : PTm n :=
  pairT (pairT P l) (pairT a (originalData U V j p payload z))
ipra_subst rowArgs

private def pairedBody : PTm 2 :=
  pairAddBody (phaseBody positiveFrequency gaussianBody) (multiplyBody (phaseBody negativeFrequency gaussianBody))

private def pairedArgs (P l a U V j p z : PTm n) : PTm n :=
  pairT (rowArgs P l a U V j p zero z) (pairT (paritySign j) (rowArgs P l a U V j p P z))
ipra_subst pairedArgs

private theorem paired_sum (P l a N U V j p z : PTm n) :
    Γ ⊢[PRAAx] sum pairedBody N (pairedArgs P l a U V j p z) ≐
      qadd (phaseSum positiveFrequency gaussianBody P l a N (originalData U V j p zero z))
        (qmul (paritySign j) (phaseSum negativeFrequency gaussianBody P l a N (originalData U V j p P z))) := by
  let f := phaseBody positiveFrequency gaussianBody
  let g := phaseBody negativeFrequency gaussianBody
  let x := rowArgs P l a U V j p zero z
  let y := rowArgs P l a U V j p P z
  exact (qsum_compile_add f (multiplyBody g) N x (pairT (paritySign j) y) (.eqRefl _)
    (qsum_compile_mul_left (paritySign j) g N y (.eqRefl _))).eqSymm

private theorem paired_at (P l a i U V j p z : PTm n) :
    let X := weight (succ i*U) V j z p
    let L := rootSample l P (rem (succ i*a) P)
    let R := rootSample l P (rem (negativeIndex P (succ i)*a) P)
    Γ ⊢[PRAAx] inst2 pairedBody i (pairedArgs P l a U V j p z) ≐
      qadd (qmul L X) (qmul (paritySign j) (qmul R X)) := by
  intro X L R
  let f := phaseBody positiveFrequency gaussianBody
  let g := phaseBody negativeFrequency gaussianBody
  let x := originalData U V j p zero z
  let y := originalData U V j p P z
  let u := rowArgs P l a U V j p zero z
  let v := rowArgs P l a U V j p P z
  have pos : Γ ⊢[PRAAx] inst2 f i u ≐ qmul L X := by
    have read := phase_at (Γ := Γ) positiveFrequency gaussianBody P l a i x
    rw [positive_frequency_at] at read
    exact read.eqTrans (qmul_congr (.eqRefl _) (gaussian_at_parameter i U V j p zero z))
  have neg : Γ ⊢[PRAAx] inst2 g i v ≐ qmul R X := by
    have read := phase_at (Γ := Γ) negativeFrequency gaussianBody P l a i y
    have e : Γ ⊢[PRAAx] rootSample l P (rem (inst2 negativeFrequency i y*a) P) ≐ R := by
      ipra_congr (rootSample (var 0) (var 1) (rem (var 2*var 3) (var 1)) : PTm 4)
        with [.eqRefl l, .eqRefl P, negative_frequency_at P i U V j p z, .eqRefl a]
        using [CharacterRootObservation.subst_rootSample, rem, subst_ap2]
    exact read.eqTrans (qmul_congr e (gaussian_at_parameter i U V j p P z))
  exact qsum_read_add f (multiplyBody g) i u (pairT (paritySign j) v) pos
    (qsum_read_mul_left g (paritySign j) i v neg)

theorem even_kernel (P l a N U V p z : PTm n) :
    Γ ⊢[PRAAx] kernel P l a N V (P*U) zero p z ≐ TwistThetaEvenDualKernel.kernel P l a N U V p z := by
  change Γ ⊢[PRAAx] qadd (TwistThetaEvenDualKernel.center P l a U p z) _ ≐ qadd _ _
  apply qadd_congr (.eqRefl _)
  refine (paired_sum P l a N V (P*U) zero p z).eqSymm.eqTrans ?_
  ipra_qsum_congr [_live] using [subst_pairedArgs, TwistThetaOrdinaryDualKernel.subst_data, subst_pairT, PTm.subst_mul]
  ipra_scope i sh Δ shifting [P,l,a,U,V,p,z]
  have look := paired_at (Γ := Δ) P' l' a' i V' (P'*U') zero p' z'
  have eq := TwistThetaEvenDualKernel.body_at (Γ := Δ) P' l' a' i U' V' p' z'
  have sign : Δ ⊢[PRAAx] paritySign (zero : PTm (n+1)) ≐ GaussianRationalSyntheticDivision.qone := sel_zero (.eqRefl _)
  refine look.eqTrans (?_ : Δ ⊢[PRAAx] _ ≐ _)
  refine (?_ : Δ ⊢[PRAAx] _ ≐ qmul (TwistThetaEvenModeDecay.phaseSum P' l' a' (succ i))
    (weight (succ i*V') (P'*U') zero z' p')).eqTrans eq.eqSymm
  ipra_gauss_eq with [sign] using [TwistThetaEvenModeDecay.phaseSum, TwistThetaPeriodizedFourierFold.mode]

theorem odd_kernel (P l a N U V p z : PTm n) (hPU : Γ ⊢[PRAAx] le one (P*U)) :
    Γ ⊢[PRAAx] kernel P l a N V (P*U) one p z ≐ qnegative (TwistThetaOrdinaryDualKernel.kernel P l a N U V p z) := by
  let A := P*U
  let v := weight zero A one z p
  have coord : Γ ⊢[PRAAx] radiusPoint zero A ≐ qzero :=
    GaussianRationalHorner.canonical_unique _ _ (GaussianDominantPairAlgebra.radiusNumerator zero) A
      (ofGaussian_canonical _ _ hPU) GaussianRationalSyntheticDivision.qzero_canonical hPU
      (GaussianDominantPairAlgebra.radius_represents zero A hPU) (GaussianRationalHorner.zero_represents A)
  have vzero : Γ ⊢[PRAAx] v ≐ qzero :=
    (qmul_congr ((power_one _ (ofGaussian_canonical _ _ hPU)).eqTrans coord) (.eqRefl _)).eqTrans (qmul_zero_left _)
  have c0 : Γ ⊢[PRAAx] center P l a A one p z ≐ qzero :=
    (qmul_congr (.eqRefl _) vzero).eqTrans (GaussianRationalSyntheticDivision.qmul_zero_right _)
  let F := TwistThetaOrdinaryDualKernel.body
  let x := pairT a (TwistThetaOrdinaryDualKernel.data P l U V p z)
  let W := qnegative (sum F N x)
  have eq : Γ ⊢[PRAAx] sum pairedBody N (pairedArgs P l a V A one p z) ≐ W := by
    refine (?_ : Γ ⊢[PRAAx] _ ≐ _).eqTrans (qsum_compile_neg F N x (.eqRefl _)).eqSymm
    ipra_qsum_congr [_live] using [A, x, subst_pairedArgs, TwistThetaOrdinaryDualKernel.subst_data, subst_pairT, PTm.subst_mul]
    ipra_scope i sh Δ shifting [P,l,a,U,V,p,z]
    have look := paired_at (Γ := Δ) P' l' a' i V' (P'*U') one p' z'
    have row := TwistThetaOrdinaryDualKernel.body_at (Γ := Δ) P' l' a' i U' V' p' z'
    have endRead := MetricTactics.qnegative_congr row
    have sign : Δ ⊢[PRAAx] paritySign (one : PTm (n+1)) ≐ GaussianRationalMatrixFiniteSums.minusOne := sel_one (.eqRefl _)
    refine look.eqTrans (?_ : Δ ⊢[PRAAx] _ ≐ _)
    refine (?_ : Δ ⊢[PRAAx] _ ≐ qnegative (qmul (TwistThetaOrdinaryDualKernel.phaseDifference P' l' a' (succ i))
      (weight (succ i*V') (P'*U') one z' p'))).eqTrans endRead.eqSymm
    ipra_gauss_eq with [sign] using [TwistThetaOrdinaryDualKernel.phaseDifference]
  have read := qadd_congr c0 ((paired_sum P l a N V A one p z).eqSymm.eqTrans eq)
  exact read.eqTrans (GaussianRationalSyntheticDivision.qzero_add W
    (GaussianRationalMetric.qnegative_canonical _))

#print axioms even_kernel
#print axioms odd_kernel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedFourierKernel
