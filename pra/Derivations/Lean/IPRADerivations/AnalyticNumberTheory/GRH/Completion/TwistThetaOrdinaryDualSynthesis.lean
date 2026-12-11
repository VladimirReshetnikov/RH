import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDualColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryGaussClock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPanelVariation

/-! The exact signed Fourier synthesis of the ordinary dual theta sum.
The plus imaginary phase of the first moment and the negative parity
of the residue sum give the minus imaginary Gauss multiplier. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDualSynthesis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open GaussianFourierPhasePoint (point point_negate)
open GaussianRationalFubini (rowFirst)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMetric (qnegative)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open MetricTactics (qnegative_congr)
open RationalGaussianEmbedding (embed)
open TwistThetaCandidateReadback (primeThetaBody primeCharacter)
open TwistThetaGaussianParityVariation (sample)
open TwistThetaOrdinaryAmplitudes (plainBody plain_at)
open TwistThetaOrdinaryDualColumns (matrix signed_column)
open TwistThetaOrdinaryDualKernel (data subst_data)
open TwistThetaOrdinaryGaussClock (multiplier)
open TwistThetaOrdinaryGaussRows (gaussSum subst_gaussSum)
open TwistThetaOriginalCoefficients (originalBody originalData subst_originalData)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaPanelVariation (prime_sample_at)
open TwistThetaPoissonGaussWeight (reflectedSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem theta_entry (P i U V q z : PTm n) :
    Γ ⊢[PRAAx] inst2 (primeThetaBody (originalBody plainBody)) i
        (pairT P (originalData V (P*U) one q zero z)) ≐
      qmul (primeCharacter P (succ i)) (sample (succ i*V) (P*U) one z q) := by
  refine (prime_sample_at plainBody i P V (P*U) one q zero z).eqTrans ?_
  rw [plain_at]
  ipra_gauss_eq

/-- Sum the two opposite modes at every positive index, keeping the
original Gaussian clock independent of the Gauss sum clock. -/
theorem summed_columns (P l N U V q z : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one)
    (class7 : Γ ⊢[PRAAx] rem P (num 8) ≐ num 7) :
    let y := qmul (gaussSum P l) (thetaSum plainBody N P V (P*U) one q zero z)
    Γ ⊢[PRAAx] rowFirst matrix P N (data P l U V q z) ≐ qnegative (qadd y y) := by
  intro y
  ipra_qsum_fubini
  unfold y thetaSum
  ipra_qsum_congr [_hi] with [hp, odd, class7] using [subst_gaussSum, subst_data, subst_originalData,
    AnalyticNumberTheory.Fermat.subst_prime, par, rem, subst_ap2]
  ipra_scope i sh Δ shifting [P, l, U, V, q, z]
  have read := qmul_congr (.eqRefl (gaussSum P' l')) (theta_entry (Γ := Δ) P' i U' V' q' z')
  exact (signed_column P' l' i U' V' q' z' hp odd class7).eqTrans
    (qnegative_congr (qadd_congr read read)).eqSymm

private theorem oriented (a b g y : PTm n) :
    let x := qmul g y
    let z := qmul b (qmul (qmul (qnegative a) g) y)
    Γ ⊢[PRAAx] qmul (qmul a b) (qnegative (qadd x x)) ≐ qadd z z := by
  intro x z
  ipra_gauss_eq using [x, z]

/-- Summing the normalized signed kernel against the ordinary character
gives twice the exact reflected sample, with no norm or phase error. -/
theorem synthesis (P l N U V q z : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one)
    (class7 : Γ ⊢[PRAAx] rem P (num 8) ≐ num 7) :
    let factor := qmul (point false one one) (embed (fraction V (P*U)))
    let y := thetaSum plainBody N P V (P*U) one q zero z
    let target := reflectedSample (multiplier true P l) y P U V
    Γ ⊢[PRAAx] qmul factor (rowFirst matrix P N (data P l U V q z)) ≐ qadd target target := by
  intro factor y target
  let a := point false (one : PTm n) one
  let b := embed (fraction V (P*U))
  let g := gaussSum P l
  have sign := point_negate (Γ := Γ) one one (le_refl one)
  have read : Γ ⊢[PRAAx] qmul b (qmul (qmul (qnegative a) g) y) ≐ target :=
    qmul_congr (.eqRefl _) (qmul_congr (qmul_congr sign (.eqRefl _)) (.eqRefl _))
  exact (qmul_congr (.eqRefl factor) (summed_columns P l N U V q z hp odd class7)).eqTrans
    ((oriented a b g y).eqTrans (qadd_congr read read))

#print axioms summed_columns
#print axioms synthesis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDualSynthesis
