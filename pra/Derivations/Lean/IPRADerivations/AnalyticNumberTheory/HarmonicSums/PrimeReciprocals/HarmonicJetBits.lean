import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicBinaryLength
import IPRADerivations.Foundations.BinaryRatio

/-! # Binary size for harmonic factorials with a linear correction

Bound a jet with numerator E log(j!) + j V uniformly in both
harmonic parameters. For a correction V bounded by C E log b,
only the binary lengths of j! and b are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicJetBits

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.StrictBinaryLength (strictBinaryLength subst_strictBinaryLength)
open HarmonicBinaryLength (log_num_le_digits)
open HarmonicDyadic (harmonicLogNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E V C b M F : PTm n}

def bits (C b j : PTm n) := strictBinaryLength (fact j) + j*C*strictBinaryLength b

ipra_subst bits [subst_strictBinaryLength,fact,subst_ap2]

theorem price (j : PTm n) (hv : Γ ⊢[PRAAx] le V (C*E*harmonicLogNumerator M b F)) :
    Γ ⊢[PRAAx] le (E*harmonicLogNumerator M (fact j) F + j*V) (E*F*bits C b j) := by
  have first := log_num_le_digits (Γ := Γ) M F (fact j)
  have second := log_num_le_digits (Γ := Γ) M F b
  unfold bits
  ipra_le 𝔞 E*sl first + 𝔞 j*sl hv + 𝔞 (j*C*E)*sl second

theorem pair_price (u v j k : PTm n) (hv : Γ ⊢[PRAAx] le V (C*E*harmonicLogNumerator M b F)) :
    Γ ⊢[PRAAx] le (u*(E*harmonicLogNumerator M (fact j) F + j*V) +
        v*(E*harmonicLogNumerator M (fact k) F + k*V))
      (E*F*(u*bits C b j + v*bits C b k)) := by
  ipra_le 𝔞 u*sl (price j hv) + 𝔞 v*sl (price k hv)

#print axioms price
#print axioms pair_price

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicJetBits
