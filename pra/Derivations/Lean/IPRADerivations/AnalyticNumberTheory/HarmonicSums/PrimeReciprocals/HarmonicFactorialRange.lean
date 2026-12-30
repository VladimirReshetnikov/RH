import IPRADerivations.Analysis.RationalArithmetic.Powers.PochhammerBounds
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicBinaryLength

/-! # A uniform bound for harmonic factorial prices

For an argument at most b, both the factorial contribution and
a linear correction bounded in terms of log b admit a quadratic
bound in b, with no mesh or horizon restriction. -/

set_option autoImplicit false
set_option maxHeartbeats 1690000
set_option maxRecDepth 27300

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicBinaryLength

open_ipra

open LeanProofs.IPRA.Analysis.Pochhammer (factorial_power)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.DyadicGain (le_pow_self)
open HarmonicDyadic (harmonicLogNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E V C b M F : PTm n}

theorem factorial_range (j : PTm n) (hj : Γ ⊢[PRAAx] le j b)
    (hv : Γ ⊢[PRAAx] le V (C*E*harmonicLogNumerator M b F)) :
    Γ ⊢[PRAAx] le (E*harmonicLogNumerator M (fact j) F + j*V)
      ((C+one)*E*F*b*b) := by
  have dy := le_pow_self (Γ := Γ) b
  have cap : Γ ⊢[PRAAx] le (fact j) (pw two (b*b)) :=
    le_trans (factorial_power j) (le_trans (pw_le_pw j (le_trans hj dy))
      (le_congr (pw_pow _ _ _).eqSymm (.eqRefl _) (pw_le_pw_exp Common.one_le_two
        (mul_le_mul_left b hj))))
  have first := log_num_le_cutoff M F (fact j) _ cap
  have second := log_num_le_cutoff M F b b dy
  ipra_le 𝔞 E*sl first + 𝔞 j*sl hv + 𝔞 (j*C*E)*sl second + 𝔞 (C*E*F*b)*sl hj

theorem factorial_pair_range (u f w : PTm n) (hu : Γ ⊢[PRAAx] le u f)
    (hw : Γ ⊢[PRAAx] le w b) (hv : Γ ⊢[PRAAx] le V (C*E*harmonicLogNumerator M b F)) :
    Γ ⊢[PRAAx] le (u*(E*harmonicLogNumerator M (fact b) F + b*V) +
      monus f u*(E*harmonicLogNumerator M (fact w) F + w*V)) ((C+one)*E*F*f*b*b) := by
  ipra_le 𝔞 u*sl (factorial_range b (le_refl _) hv) +
    𝔞 (monus f u)*sl (factorial_range w hw hv) with
    𝔞 ((C+one)*E*F*b*b)*natEq (eq_add_of_le hu)

#print axioms factorial_range
#print axioms factorial_pair_range

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicBinaryLength
