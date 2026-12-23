import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalCyclicPower
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmHarmonic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisSourceDegree
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimeLogarithmColumn

/-! # Logarithmic cost of a ramified short source column

The degree is at most 12 f a. The next f a logarithms cover both
the harmonic error on that power and all f cyclic differences. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCyclicSourceCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GammaEulerMesh (factorial_positive)
open GaussianRationalSyntheticBounds (natCode)
open PrimeRemainderHarmonicBound (logNum)
open Products (fact)
open RationalCyclicAction (bound)
open RationalLogarithmRate (under under_cyclic_power under_mono under_nat_harmonic under_scaled)
open RationalSupMetric (numeratorOf denominatorOf)
open SpreadColumnBasis (sourceBase sourceBound sourceDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem price (k f c a M F E A : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hk : Γ ⊢[PRAAx] le k a) (hc : Γ ⊢[PRAAx] le c a)
    (hm : Γ ⊢[PRAAx] le one M) (logs : Γ ⊢[PRAAx] le (num 16*F) A) :
    Γ ⊢[PRAAx] zle
      ((ZT.ofNat (num 6*sourceDegree k f c)*ZT.ofNat (M*A+F) +
        ZT.ofNat (two*f*(M*F)))*ZT.ofNat (E*F))
      (ZT.ofNat (num 13*E*f*a*A)*ZT.ofNat (M*F)) := by
  ipra_zle [sourceDegree]
    𝔞 (E*F*f)*(6*𝔞 (M*A+F)*(sl hk+sl hc) + 𝔞 (a*M)*sl logs +
      12*𝔞 (a*F)*sl hm + 2*𝔞 (M*F)*sl ha + 2*𝔞 (a*M*F))

/-- Price the cap from the actual box count c at the diagram denominator E·L!. -/
theorem source_cap (k f h c a b M L E : PTm n)
    (h₁ : Γ ⊢[PRAAx] le one (sourceBase k f h))
    (h₂ : Γ ⊢[PRAAx] le (sourceBase k f h) b)
    (ha : Γ ⊢[PRAAx] le one a) (hk : Γ ⊢[PRAAx] le k a) (hc : Γ ⊢[PRAAx] le c a)
    (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*succ b) L)
    (he : Γ ⊢[PRAAx] le one E)
    (logs : Γ ⊢[PRAAx] le (num 16*fact L) (logNum M (fact L) b)) :
    let q := bound (natCode (sourceBound k f h c)) f
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) (E*fact L)
      (ZT.ofNat (num 13*E*f*a*logNum M (fact L) b)) := by
  let F := fact L
  let A := logNum M F b
  have hf := factorial_positive (Γ := Γ) L
  have hd := Common.one_le_mul _ _ hm hf
  have base : Γ ⊢[PRAAx] under (sourceBase k f h) one (M*F) (ZT.ofNat (M*A+F)) :=
    under_mono (.andI h₁ (le_refl one)) (under_nat_harmonic (le_trans h₁ h₂) hm hl)
      (by ipra_le sl h₂)
  have cap := under_cyclic_power (num 6*sourceDegree k f c) f hd base
  exact under_scaled hd (Common.one_le_mul _ _ he hf) cap (price k f c a M F E A ha hk hc hm logs)

#print axioms source_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCyclicSourceCap
