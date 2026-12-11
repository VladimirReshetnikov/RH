import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedFourierKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedResidueSum

/-! The original even and odd finite kernels, summed against the
primitive character, give the exact bilateral Fourier expression. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedKernelFold

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (qnegative)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaBilateralDualPrefix (bilateralPrefix)
open TwistThetaResidueClasses (nativeTwist)
open TwistThetaRetainedFourierSynthesis (kernel_row sum_kernel_rows payload)
open TwistThetaRetainedResidueSum (weightedSum subst_input)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def foldData (P l N U V p z : PTm n) : PTm n := pairVector 6 ![P,l,N,U,V,p,z]
ipra_subst foldData [pairVector, subst_pairT]

def term (odd : Bool) (P l a N U V p z : PTm n) : PTm n :=
  if odd then TwistThetaOrdinaryDualKernel.kernel P l a N U V p z
  else TwistThetaEvenDualKernel.kernel P l a N U V p z

private theorem subst_term {m : ℕ} (σ : Fin n → PTm m) (odd : Bool) (P l a N U V p z : PTm n) :
    Syn.subst σ (term odd P l a N U V p z) =
      term odd (Syn.subst σ P) (Syn.subst σ l) (Syn.subst σ a) (Syn.subst σ N)
        (Syn.subst σ U) (Syn.subst σ V) (Syn.subst σ p) (Syn.subst σ z) := by
  cases odd <;> simp [term, TwistThetaOrdinaryDualKernel.subst_kernel, TwistThetaEvenDualKernel.subst_kernel]

ipra_subst payload [TwistThetaFiniteFourierFubini.subst_data, TwistThetaGaussPermutation.data,
  TwistThetaGaussianParityVariation.subst_sample, TwistThetaOriginalCoefficients.subst_originalData,
  TwistThetaNativeParitySign.subst_paritySign]

private def template (odd : Bool) : PTm 8 :=
  term odd (var 1) (var 2) (var 0) (var 3) (var 4) (var 5) (var 6) (var 7)

def foldBody (odd : Bool) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 6 (var 1))) (template odd)

theorem fold_at (odd : Bool) (P l a N U V p z : PTm n) :
    Γ ⊢[PRAAx] inst2 (foldBody odd) a (foldData P l N U V p z) ≐ term odd P l a N U V p z := by
  simpa [inst2, foldBody, template, foldData, subst_term] using
    subst_pairVector_eq (Γ := Γ) (template odd) a ![P,l,N,U,V,p,z]

theorem even_sum (q o d c l N U V p z : PTm n) :
    Γ ⊢[PRAAx] weightedSum (foldBody false) q o d c (foldData (q*d) l N U V p z) ≐
      bilateralPrefix q o d c l N V ((q*d)*U) zero p z := by
  refine (?_ : Γ ⊢[PRAAx] _ ≐ sum TwistThetaRetainedFourierSynthesis.body (q*d)
    (TwistThetaRetainedFourierSynthesis.payload q o d c l N V ((q*d)*U) zero p z)).eqTrans
    (sum_kernel_rows q o d c l N V ((q*d)*U) zero p z)
  unfold weightedSum
  ipra_qsum_congr [_live] using [subst_input, subst_foldData, subst_payload, subst_pairT, PTm.subst_mul]
  ipra_scope r sh Δ shifting [q,o,d,c,l,N,U,V,p,z]
  let P := q'*d'
  let x := foldData P l' N' U' V' p' z'
  have left := (TwistThetaRetainedResidueSum.body_at (Γ := Δ) (foldBody false) q' o' d' c' x r).eqTrans
    (qmul_congr (.eqRefl _) (fold_at false P l' r N' U' V' p' z'))
  have right := (kernel_row (Γ := Δ) q' o' d' c' l' N' V' (P*U') zero p' z' r).eqTrans
    (qmul_congr (.eqRefl _) (TwistThetaRetainedFourierKernel.even_kernel P l' r N' U' V' p' z'))
  exact left.eqTrans right.eqSymm

/-- The sign of the odd kernel is removed by the imaginary Fourier
factor. The equality here isolates that sign before normalizing time. -/
theorem odd_sum (q o d c l N U V p z : PTm n) (hPU : Γ ⊢[PRAAx] le one ((q*d)*U)) :
    Γ ⊢[PRAAx] qnegative (weightedSum (foldBody true) q o d c (foldData (q*d) l N U V p z)) ≐
      bilateralPrefix q o d c l N V ((q*d)*U) one p z := by
  refine (?_ : Γ ⊢[PRAAx] _ ≐ sum TwistThetaRetainedFourierSynthesis.body (q*d)
    (TwistThetaRetainedFourierSynthesis.payload q o d c l N V ((q*d)*U) one p z)).eqTrans
    (sum_kernel_rows q o d c l N V ((q*d)*U) one p z)
  unfold weightedSum
  ipra_qsum_congr [_live] with [hPU] using [subst_input, subst_foldData, subst_payload, subst_pairT, PTm.subst_mul]
  ipra_scope r sh Δ shifting [q,o,d,c,l,N,U,V,p,z]
  let P := q'*d'
  let C := nativeTwist q' o' d' c' r
  let x := foldData P l' N' U' V' p' z'
  let G := TwistThetaOrdinaryDualKernel.kernel P l' r N' U' V' p' z'
  have left := (TwistThetaRetainedResidueSum.body_at (Γ := Δ) (foldBody true) q' o' d' c' x r).eqTrans
    (qmul_congr (.eqRefl _) (fold_at true P l' r N' U' V' p' z'))
  have right := (kernel_row (Γ := Δ) q' o' d' c' l' N' V' (P*U') one p' z' r).eqTrans
    (qmul_congr (.eqRefl _) (TwistThetaRetainedFourierKernel.odd_kernel P l' r N' U' V' p' z' hPU))
  exact (MetricTactics.qnegative_congr left).eqTrans
    ((show Δ ⊢[PRAAx] qnegative (GaussianRationalHorner.qmul C G) ≐
      GaussianRationalHorner.qmul C (qnegative G) by ipra_gauss_eq).eqTrans right.eqSymm)

#print axioms even_sum
#print axioms odd_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedKernelFold
