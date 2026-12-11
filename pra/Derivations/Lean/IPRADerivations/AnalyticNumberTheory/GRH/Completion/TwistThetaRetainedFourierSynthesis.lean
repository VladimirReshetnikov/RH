import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaBilateralDualPrefix
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Exact synthesis of the two Fourier half-lattices and the central
mode against the sampled inducing character. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedFourierSynthesis

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootObservation (rootSample)
open GaussianInverseBinomialRows (pairAddBody)
open GaussianRationalFiniteSum (sum multiplyBody)
open GaussianRationalFubini (rowSumBody row_sum_at)
open GaussianRationalHorner (qadd qmul)
open QSumTactics (qsum_compile_add qsum_compile_mul_left qsum_read_add qsum_read_mul_left)
open TwistThetaBilateralDualPrefix
  (negativeFrequency bilateralPrefix negative_prefix_by_classes)
open TwistThetaDualClassFold (positiveFrequency gaussianBody dual_prefix_by_classes)
open TwistThetaFiniteFourierFubini (matrix data phaseSum row_at)
open TwistThetaGaussFrequency (frequencyBody frequency_at)
open TwistThetaGaussianParityVariation renaming sample → weight
open TwistThetaNativeParitySign (paritySign)
open TwistThetaOriginalCoefficients (originalData)
open TwistThetaResidueClasses (nativeTwist)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def center (P l a V j p z : PTm n) : PTm n :=
  qmul (rootSample l P (rem (zero*a) P)) (weight zero V j z p)

def kernel (P l a N U V j p z : PTm n) : PTm n :=
  let x := originalData U V j p P z
  qadd (center P l a V j p z)
    (qadd (phaseSum positiveFrequency gaussianBody P l a N (originalData U V j p zero z))
      (qmul (paritySign j) (phaseSum negativeFrequency gaussianBody P l a N x)))

private def positiveBody : PTm 2 := rowSumBody (matrix positiveFrequency gaussianBody)
private def negativeBody : PTm 2 := rowSumBody (matrix negativeFrequency gaussianBody)
private def centerBody : PTm 2 := multiplyBody frequencyBody

def body : PTm 2 := pairAddBody centerBody (pairAddBody positiveBody (multiplyBody negativeBody))

def payload (q o d c l N U V j p z : PTm n) : PTm n :=
  let positive := pairT N (data q o d c l (originalData U V j p zero z))
  let negative := pairT N (data q o d c l (originalData U V j p (q*d) z))
  let central := pairT (weight zero V j z p) (TwistThetaGaussPermutation.data q o d c l zero)
  pairT central (pairT positive (pairT (paritySign j) negative))

/-- The kernel is assembled from the original phase and Gaussian
coefficients at the same residue. No character approximation is used. -/
theorem kernel_row (q o d c l N U V j p z a : PTm n) :
    Γ ⊢[PRAAx] inst2 body a (payload q o d c l N U V j p z) ≐
      qmul (nativeTwist q o d c a) (kernel (q*d) l a N U V j p z) := by
  let P := q*d
  let W := nativeTwist q o d c a
  let x := originalData U V j p P z
  let x₀ := originalData U V j p zero z
  let T := weight zero V j z p
  let S := paritySign j
  let z₀ := TwistThetaGaussPermutation.data q o d c l zero
  let zp := pairT N (data q o d c l x₀)
  let zn := pairT N (data q o d c l x)
  have e₀ := qsum_read_mul_left frequencyBody T a z₀ (frequency_at (Γ := Γ) q o d c l zero a)
  have positiveRead := (row_sum_at (Γ := Γ) (matrix positiveFrequency gaussianBody) a N (data q o d c l x₀)).eqTrans
    (row_at positiveFrequency gaussianBody q o d c l a N x₀)
  have negativeRead := (row_sum_at (Γ := Γ) (matrix negativeFrequency gaussianBody) a N (data q o d c l x)).eqTrans
    (row_at negativeFrequency gaussianBody q o d c l a N x)
  have rest := qsum_read_add positiveBody (multiplyBody negativeBody) a zp (pairT S zn) positiveRead
    (qsum_read_mul_left negativeBody S a zn negativeRead)
  have entire := qsum_read_add centerBody (pairAddBody positiveBody (multiplyBody negativeBody)) a
    (pairT T z₀) (pairT zp (pairT S zn)) e₀ rest
  refine entire.eqTrans ?_
  ipra_gauss_eq using [kernel, center, W, P, x, T, S]

/-- Summing the signed kernel over the physical residues gives
exactly the two dual prefixes and their central term. -/
theorem sum_kernel_rows (q o d c l N U V j p z : PTm n) :
    Γ ⊢[PRAAx] sum body (q*d) (payload q o d c l N U V j p z) ≐
      bilateralPrefix q o d c l N U V j p z := by
  let T := weight zero V j z p
  let S := paritySign j
  let P := q*d
  let z₀ := TwistThetaGaussPermutation.data q o d c l zero
  let zp := pairT N (data q o d c l (originalData U V j p zero z))
  let zn := pairT N (data q o d c l (originalData U V j p P z))
  have mid := qsum_compile_mul_left (Γ := Γ) T frequencyBody P z₀ (.eqRefl _)
  have pos := (dual_prefix_by_classes (Γ := Γ) q o d c l N U V j p z).eqSymm
  have neg := qsum_compile_mul_left S negativeBody P zn
    ((negative_prefix_by_classes (Γ := Γ) q o d c l N U V j p z).eqSymm)
  exact (qsum_compile_add centerBody (pairAddBody positiveBody (multiplyBody negativeBody)) P
    (pairT T z₀) (pairT zp (pairT S zn)) mid
    (qsum_compile_add positiveBody (multiplyBody negativeBody) P zp (pairT S zn) pos neg)).eqSymm

#print axioms kernel_row
#print axioms sum_kernel_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedFourierSynthesis
