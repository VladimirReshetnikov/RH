import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianParityVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryGaussFourier
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeClassParity

/-! The signed reciprocal kernel for one residue of the ordinary
quadratic twist. The phase used in synthesis is the complementary
phase of the positive Fourier mode. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDualKernel

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootObservation (rootSample subst_rootSample)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open TwistThetaGaussianParityVariation (sample subst_sample)
open TwistThetaNativeClassParity (negativeIndex subst_negativeIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phaseDifference (P l a j : PTm n) : PTm n :=
  qsub (rootSample l P (rem (negativeIndex P j*a) P)) (rootSample l P (rem (j*a) P))

ipra_subst phaseDifference [subst_qsub, subst_rootSample, subst_negativeIndex, rem, subst_ap2]

def data (P l U V q z : PTm n) : PTm n := pairVector 5 ![P,l,U,V,q,z]

ipra_subst data [pairVector, subst_pairT]

private def summand : PTm 8 :=
  let j := succ (var 0)
  qmul (phaseDifference (var 2) (var 3) (var 1) j)
    (sample (j*var 5) (var 2*var 4) one (var 7) (var 6))

def body : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 6 (var 1))) summand

def kernel (P l a N U V q z : PTm n) : PTm n := sum body N (pairT a (data P l U V q z))

ipra_subst kernel [subst_sum, subst_data]

theorem body_at (P l a i U V q z : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (pairT a (data P l U V q z)) ≐
      qmul (phaseDifference P l a (succ i)) (sample (succ i*V) (P*U) one z q) := by
  simpa [inst2, body, summand, data, pairVector, subst_phaseDifference, subst_sample, one] using
    subst_pairVector_eq (Γ := Γ) summand i ![a,P,l,U,V,q,z]

#print axioms body_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDualKernel
