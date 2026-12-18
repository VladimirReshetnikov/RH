import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertActionTests
import IPRADerivations.Algebra.DividedPowers.SepticInertThreeModFour
import IPRADerivations.Algebra.DividedPowers.LemniscaticTheta
import IPRADerivations.Algebra.DividedPowers.CubicInertThreeModFour
import IPRADerivations.Algebra.PolynomialWords.RootlessNonresidue

/-! # The inert tests for three curves without a hypothesis on the curve

`inert_action_tests` applied to the hypotheses proved in
`Algebra/DividedPowers/SepticInertThreeModFour`,
`Algebra/DividedPowers/CubicInertThreeModFour` and
`Algebra/DividedPowers/LemniscaticTheta`. In each statement the prime is a
term, `d ≥ 1` is arbitrary and the precision is `p^(2d)`. The conclusion is
the conjunction of the four tests of the criterion: the parameter packet with
`u = −1/b`, the dilation of the curve series with the lifted parameter
equation, the integral twist over the translated extension, and the logarithm
result. There is no hypothesis on the curve.

* `septic_inert_criterion`: discriminant `−7`, the curve
  `y² + c·x·y = x³ + x` with the explicit fourth root `c` of 63, for a prime
  `p ≡ 3, 19, 27 (mod 28)` that does not divide 3.
* `cubic_inert_criterion`: discriminant `−3`, with the explicit fourth root
  `c` of 48, for a prime `p ≡ 11 (mod 12)`.
* `lemniscatic_inert_criterion`: discriminant `−4`, the curve `y² = x³ + x`,
  for a prime `p ≡ 3 (mod 4)`.

The congruence conditions give that `x² + δ` has no root modulo `p`
(`Algebra/PolynomialWords/RootlessNonresidue`) and `p ≡ 3 (mod 4)`.

These are examples. None of the three is the curve of the intended family. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open DividedPowers.Cleared (scalarCurveAction)
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open DividedPowers.TableRing DividedPowers.OrdinaryRing
open HeckeColengthResidueSums (scalarVector)
open ModularArithmetic (primePowerInverse)
open TerminalJetExponential (inertDegree inert_square)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_not_dvd weightedRoot)
open WordField (maximal)
open MonicCoefficients (translationEmbeddingData translatedData translatedRelation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The inert tests for the curve of discriminant `−7` at a prime `p ≡ 3 (mod 4)`. -/
theorem septic_inert_criterion (p d S s S₀ : PTm n)
    {r : ℕ} (class28 : r = 3 ∨ r = 19 ∨ r = 27)
    (hp : Γ ⊢[PRAAx] prime p) (h28 : Γ ⊢[PRAAx] rem p (num 28) ≐ num r)
    (three : Γ ⊢[PRAAx] neg (rem (num 3) p ≐ zero)) (hd : Γ ⊢[PRAAx] le one d) :
    let e := p*p+p*p+p+p
    let K := (d+d) + (e+e)
    let H := half p * pw p (pred K)
    let c := pw (num 63) ((half H + one) * (half H + one))
    ∃ g : PTm n,
      let δ := (num 7 : PTm n)
      let D := inertDegree p
      let q := pw p (d+d)
      let a := coeffScale q D c (MonicBasis.basis q D zero)
      let b := Cleared.inertLeadingScalar p D a
      let j := primePowerInverse p (d+d) b
      let u := pred q * j
      let R := weightedRoot q p u
      let J := two * D
      let rr := translatedRelation q p D u δ
      let x := translationEmbeddingData q p D s u δ
      let yy := translatedData q D R S δ
      let α := translatedSpeed p (d+d) D s u δ (primePowerInverse p one δ) (primePowerInverse p one two)
      let G := maximal p two (rem δ p)
      let l := rem G p
      let m := coef p G one
      let cn := primePowerInverse p one (mixedNorm δ l m)
      let e₀ := num 4 * (primePowerInverse p (d+d) (num 3) * (c*c))
      let i2 := primePowerInverse p (d+d) two
      let iδ := primePowerInverse p (d+d) δ
      let w₀ := pred q * (i2 * e₀)
      let h := coeffScalar q D R S (iδ * (p * (i2 * w₀)))
      let L := actionScalar q D R S
      let V := scalarVector q D (pred q) (L b)
      let X := MonicBasis.basis q D one
      let Z := linearSpeed q J rr s l m α
      let z := coeffLift p (d+d) J rr s Z
      let E := inertCoordinate packedEvalBody MonicCoefficients.evenRetraction p (d+d) D D d a J rr s x yy l m α g
      Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a ⋏
        integralTwist p (d+d) J rr s d two z cn
          (jetMap packedEvalBody (succ d) x (curveSeries p (d+d) D R S X d a h)) ⋏
        inertLogResult p d R S V a h (inertLogCoefficient p d R S (L u) a E) := by
  intro e K H c
  have cls := PolynomialWords.noRoot_seven_mod_twenty_eight class28 hp h28
  have h4 := cls.andE₁
  have miss := cls.andE₂
  have f := ModularArithmetic.three_mod_four p h4
  have pos := le_trans Common.one_le_two hp.andE₁
  obtain ⟨g, t, T, inputs, sym, hT, scalars, theta⟩ :=
    Cleared.septic_inert_mod_four p d S s S₀ hp h4 three miss hd
  have seeds := inputs.andE₂.andE₁
  have r4 := seeds.andE₂.andE₂.andE₂.andE₂
  refine ⟨g, ?_⟩
  exact inert_action_tests packedEvalBody MonicCoefficients.evenRetraction p d S _ _ _ _ s _ _ _ _ _ _ _ g _ _ (num 7) t T _ _
    hp hd f.andE₁ inputs.andE₁ r4.andE₂.andE₂.andE₂.andE₂.andE₁ r4.andE₂.andE₂.andE₁
    r4.andE₂.andE₂.andE₂.andE₁
    (.andI seeds.andE₁ (.andI seeds.andE₂.andE₁ (.andI seeds.andE₂.andE₂.andE₁
      (.andI seeds.andE₂.andE₂.andE₂.andE₁ (.andI sym inputs.andE₂.andE₂)))))
    r4.andE₁ r4.andE₂.andE₁ (noRoot_not_dvd pos miss) r4.andE₂.andE₂.andE₂.andE₂.andE₂
    hT scalars.andE₁ scalars.andE₂.andE₁ scalars.andE₂.andE₂ theta

#print axioms septic_inert_criterion

/-- The inert tests for the curve of discriminant `−3` at a prime `p ≡ 3 (mod 4)`. -/
theorem cubic_inert_criterion (p d S s S₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h12 : Γ ⊢[PRAAx] rem p (num 12) ≐ num 11)
    (hd : Γ ⊢[PRAAx] le one d) :
    let e := p*p+p*p+p+p
    let K := (d+d) + (e+e)
    let H := half p * pw p (pred K)
    let c := pw (num 48) ((half H + one) * (half H + one))
    ∃ g : PTm n,
      let δ := (num 3 : PTm n)
      let D := inertDegree p
      let q := pw p (d+d)
      let a := coeffScale q D c (MonicBasis.basis q D zero)
      let b := Cleared.inertLeadingScalar p D a
      let j := primePowerInverse p (d+d) b
      let u := pred q * j
      let R := weightedRoot q p u
      let J := two * D
      let rr := translatedRelation q p D u δ
      let x := translationEmbeddingData q p D s u δ
      let yy := translatedData q D R S δ
      let α := translatedSpeed p (d+d) D s u δ (primePowerInverse p one δ) (primePowerInverse p one two)
      let G := maximal p two (rem δ p)
      let l := rem G p
      let m := coef p G one
      let cn := primePowerInverse p one (mixedNorm δ l m)
      let e₀ := two * ((primePowerInverse p (d+d) two * primePowerInverse p (d+d) two) * (c*c))
      let i2 := primePowerInverse p (d+d) two
      let iδ := primePowerInverse p (d+d) δ
      let w₀ := pred q * (i2 * e₀)
      let h := coeffScalar q D R S (iδ * (p * (i2 * w₀)))
      let L := actionScalar q D R S
      let V := scalarVector q D (pred q) (L b)
      let X := MonicBasis.basis q D one
      let Z := linearSpeed q J rr s l m α
      let z := coeffLift p (d+d) J rr s Z
      let E := inertCoordinate packedEvalBody MonicCoefficients.evenRetraction p (d+d) D D d a J rr s x yy l m α g
      Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a ⋏
        integralTwist p (d+d) J rr s d two z cn
          (jetMap packedEvalBody (succ d) x (curveSeries p (d+d) D R S X d a h)) ⋏
        inertLogResult p d R S V a h (inertLogCoefficient p d R S (L u) a E) := by
  intro e K H c
  have cls := PolynomialWords.noRoot_three_mod_twelve hp h12
  have h4 := cls.andE₁
  have miss := cls.andE₂
  have f := ModularArithmetic.three_mod_four p h4
  have pos := le_trans Common.one_le_two hp.andE₁
  obtain ⟨g, t, T, inputs, sym, hT, scalars, theta⟩ :=
    Cleared.cubic_inert_mod_four p d S s S₀ hp h4 miss hd
  have seeds := inputs.andE₂.andE₁
  have r4 := seeds.andE₂.andE₂.andE₂.andE₂
  refine ⟨g, ?_⟩
  exact inert_action_tests packedEvalBody MonicCoefficients.evenRetraction p d S _ _ _ _ s _ _ _ _ _ _ _ g _ _ (num 3) t T _ _
    hp hd f.andE₁ inputs.andE₁ r4.andE₂.andE₂.andE₂.andE₂.andE₁ r4.andE₂.andE₂.andE₁
    r4.andE₂.andE₂.andE₂.andE₁
    (.andI seeds.andE₁ (.andI seeds.andE₂.andE₁ (.andI seeds.andE₂.andE₂.andE₁
      (.andI seeds.andE₂.andE₂.andE₂.andE₁ (.andI sym inputs.andE₂.andE₂)))))
    r4.andE₁ r4.andE₂.andE₁ (noRoot_not_dvd pos miss) r4.andE₂.andE₂.andE₂.andE₂.andE₂
    hT scalars.andE₁ scalars.andE₂.andE₁ scalars.andE₂.andE₂ theta

#print axioms cubic_inert_criterion

/-- The inert tests for the curve of discriminant `−4` at every odd prime where `x² + 1` has no root. -/
theorem lemniscatic_inert_criterion (p d S s S₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h4 : Γ ⊢[PRAAx] rem p (num 4) ≐ num 3)
    (hd : Γ ⊢[PRAAx] le one d) :
    ∃ g : PTm n,
      let δ := (one : PTm n)
      let D := inertDegree p
      let q := pw p (d+d)
      let a := coeffScale q D zero (MonicBasis.basis q D zero)
      let b := Cleared.inertLeadingScalar p D a
      let j := primePowerInverse p (d+d) b
      let u := pred q * j
      let R := weightedRoot q p u
      let J := two * D
      let rr := translatedRelation q p D u δ
      let x := translationEmbeddingData q p D s u δ
      let yy := translatedData q D R S δ
      let α := translatedSpeed p (d+d) D s u δ (primePowerInverse p one δ) (primePowerInverse p one two)
      let G := maximal p two (rem δ p)
      let l := rem G p
      let m := coef p G one
      let cn := primePowerInverse p one (mixedNorm δ l m)
      let i2 := primePowerInverse p (d+d) two
      let iδ := primePowerInverse p (d+d) δ
      let w₀ := pred q * (i2 * zero)
      let h := coeffScalar q D R S (iδ * (p * (i2 * w₀)))
      let L := actionScalar q D R S
      let V := scalarVector q D (pred q) (L b)
      let X := MonicBasis.basis q D one
      let Z := linearSpeed q J rr s l m α
      let z := coeffLift p (d+d) J rr s Z
      let E := inertCoordinate packedEvalBody MonicCoefficients.evenRetraction p (d+d) D D d a J rr s x yy l m α g
      Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a ⋏
        integralTwist p (d+d) J rr s d two z cn
          (jetMap packedEvalBody (succ d) x (curveSeries p (d+d) D R S X d a h)) ⋏
        inertLogResult p d R S V a h (inertLogCoefficient p d R S (L u) a E) := by
  have f := ModularArithmetic.three_mod_four p h4
  have odd := f.andE₁
  have big := f.andE₂.andE₁
  have miss := PolynomialWords.noRoot_one_mod_four hp h4
  have pos := le_trans Common.one_le_two hp.andE₁
  obtain ⟨g, t, T, inputs, sym, hT, scalars, theta⟩ :=
    Cleared.lemniscatic_inert_hypotheses p d S s S₀ hp odd big miss hd
  have seeds := inputs.andE₂.andE₁
  have r4 := seeds.andE₂.andE₂.andE₂.andE₂
  refine ⟨g, ?_⟩
  exact inert_action_tests packedEvalBody MonicCoefficients.evenRetraction p d S _ _ _ _ s _ _ _ _ _ _ _ g _ _ one t T _ _
    hp hd odd inputs.andE₁ r4.andE₂.andE₂.andE₂.andE₂.andE₁ r4.andE₂.andE₂.andE₁
    r4.andE₂.andE₂.andE₂.andE₁
    (.andI seeds.andE₁ (.andI seeds.andE₂.andE₁ (.andI seeds.andE₂.andE₂.andE₁
      (.andI seeds.andE₂.andE₂.andE₂.andE₁ (.andI sym inputs.andE₂.andE₂)))))
    r4.andE₁ r4.andE₂.andE₁ (noRoot_not_dvd pos miss) r4.andE₂.andE₂.andE₂.andE₂.andE₂
    hT scalars.andE₁ scalars.andE₂.andE₁ scalars.andE₂.andE₂ theta

#print axioms lemniscatic_inert_criterion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
