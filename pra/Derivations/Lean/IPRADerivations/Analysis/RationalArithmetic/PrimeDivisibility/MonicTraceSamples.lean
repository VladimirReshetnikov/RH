import IPRADerivations.Algebra.FiniteSeries.MonicMultiplicationTrace
import IPRADerivations.Algebra.FiniteSeries.WordIndex
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScaledAgreement
import IPRADerivations.Core.BoundedSums

/-! # Ordinary rational samples from a trace on a finite jet

Read the same weighted trace on every entry in the degree block.
The divisor removes the two clearing powers and the chosen trace
normalization. The samples can have poles at the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients (coeffMul subst_coeffMul)
open MonicCoefficients (monicMultiplicationTrace subst_monicMultiplicationTrace)
open RationalSignedInteger (natCode)
open RationalArithmetic (multiply)

variable [Coefficients] {Γ : List (Fm PTm 1)}

def traceSamples (p d t q F R S B A L J : PTm 1) : PTm 2 :=
  let Y := entry (Syn.shift J) (wordIndex (Syn.shift d) (Syn.shift L) (var 0) (Syn.shift d))
  let mul := coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
  let T := monicMultiplicationTrace (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
  scaledSample (Syn.shift p) (Syn.shift d) (Syn.shift t) (T (mul (Syn.shift B) (mul (Syn.shift A) Y)))

theorem trace_samples_at (p d t q F R S B A L J j : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le one t) :
    let z := natCode (pw p d)
    let f := traceSamples p d t q F R S B A L J
    let Y := entry J (wordIndex d L j d)
    let Z := coeffMul q F R S B (coeffMul q F R S A Y)
    Γ ⊢[PRAAx] agreesAt p (d+d) (multiply z (multiply (multiply z (inst2 f j (var 0))) (natCode t)))
      (natCode (monicMultiplicationTrace q F R S Z)) := by
  intro z f Y Z
  simp only [f,traceSamples,inst2,subst_scaledSample,subst_monicMultiplicationTrace,
    subst_coeffMul,subst_entry,subst_wordIndex,subst_shift_unary,Syn.subst_var]
  exact scaled_sample_agreement p d t (monicMultiplicationTrace q F R S Z) hp ht

#print axioms trace_samples_at

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
