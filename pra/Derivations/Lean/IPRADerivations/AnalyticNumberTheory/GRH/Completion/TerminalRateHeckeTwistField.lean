import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicQuotientNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeFixedMonic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeTwists

/-! # Local ratios inside the sample field

If the twists are already defined over the sample field, compute
the two local elements by division. No norm comparisons or further
field data are required for this choice. -/

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalIntegralBuffers (coefficients subst_coefficients)
open RationalMonicAction (quotientList)
open RationalMonicBasisTest (subst_relative)
open RationalMonicDivisibility (relative_quotient)
open RationalMonicDomain (domain subst_domain)
open RationalMonicScalarNorm (norm subst_norm)
open TerminalGainPrice (at_shift)
open RationalPrimeValuation (nonzero)
open RationalScalarRows (shaped subst_rows)
open TerminalCorrectedGram (Data)
open TerminalIndexNorm (Twists gammaRatio volumeRatio auxiliaryNorm volumeNorm)
open TerminalWeightedPair (atInput)

namespace LocalField

variable {Δ : List (Fm PTm 2)} (a : Data 1) (z : Twists)

def fromTwist : LocalField :=
  let b := atInput a (var 1 : PTm 2)
  let t := z.model a
  ⟨one,b.modulus,quotientList b.F b.G t.G b.degree,quotientList b.F b.Z t.Z b.degree⟩

def denominators :=
  let t := z.model a
  nonzero (norm t.F t.G t.degree) ⋏ nonzero (norm t.F t.Z t.degree)

private def check (F G Z m x y : PTm 2) :=
  domain (RationalScalarRows.rows F m) m ⋏ coefficients (var 0) F m ⋏
  RationalMonicBasisTest.relative (norm (RationalScalarRows.rows F m)
    (RationalScalarRows.rows G m) m) x one ⋏
  RationalMonicBasisTest.relative (norm (RationalScalarRows.rows F m)
    (RationalScalarRows.rows Z m) m) y one

private theorem transfer (F G Z x y : PTm 2) {m n : PTm 2} (e : Δ ⊢[PRAAx] m ≐ n)
    (h : Δ ⊢[PRAAx] check F G Z m x y) : Δ ⊢[PRAAx] check F G Z n x y := by
  unfold check
  ipra_rw [← e] using [subst_domain,subst_rows,subst_coefficients,subst_relative,subst_norm]
  exact h

theorem reads_twist
    (hm : Δ ⊢[PRAAx] le one (Syn.shift a.degree))
    (base : Δ ⊢[PRAAx] (same a).reads a.degree (Syn.shift (auxiliaryNorm a))
      (Syn.shift (volumeNorm a)))
    (live : Δ ⊢[PRAAx] denominators a z) :
    Δ ⊢[PRAAx] (fromTwist a z).reads a.degree (gammaRatio a z.gamma) (volumeRatio a z.volume) := by
  let b := atInput a (var 1 : PTm 2)
  let t := z.model a
  have deg : b.degree = Syn.shift a.degree := at_shift _
  have modEq : b.modulus = Syn.shift a.modulus := at_shift _
  have scale : Δ ⊢[PRAAx] one * Syn.shift a.degree ≐ b.degree := by
    rw [deg]
    exact one_mul _
  let w := fromTwist a z
  have src := transfer (Syn.shift a.modulus) (Syn.shift a.gamma) (Syn.shift a.volume)
    (Syn.shift (auxiliaryNorm a)) (Syn.shift (volumeNorm a)) scale base.andE₂
  rw [← modEq,← show b.gamma = Syn.shift a.gamma from at_shift _,
    ← show b.volume = Syn.shift a.volume from at_shift _] at src
  have ga : Δ ⊢[PRAAx] nonzero (norm b.F b.G b.degree) := src.andE₂.andE₂.andE₁.andE₁
  have vo : Δ ⊢[PRAAx] nonzero (norm b.F b.Z b.degree) := src.andE₂.andE₂.andE₂.andE₁
  have h : Δ ⊢[PRAAx] le one b.degree := by
    rw [deg]
    exact hm
  refine .andI (le_refl _) (transfer b.modulus w.gamma w.volume (gammaRatio a z.gamma)
    (volumeRatio a z.volume) scale.eqSymm ?_)
  exact .andI src.andE₁ (.andI src.andE₂.andE₁
    (.andI (relative_quotient (F := b.F) (A := b.G) (B := t.G) h (sequence_length _ _ _)
      (shaped _ _) (shaped _ _) (shaped _ _) ga live.andE₁)
      (relative_quotient (F := b.F) (A := b.Z) (B := t.Z) h (sequence_length _ _ _)
        (shaped _ _) (shaped _ _) (shaped _ _) vo live.andE₂)))

#print axioms reads_twist

end LocalField

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
