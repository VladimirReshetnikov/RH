import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayGridConcrete
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiTwo
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue

/-!
# The hypotheses of the concrete twisted identity hold together

`DecayGridConcrete.mellin_against_twisted_concrete` keeps nine hypotheses on the point, the level and
the twist. They hold at the explicit point

  `q = 1`, `d = 3`, `J = 0`, `a = 2`, `b = 1`, `H = 0`, `j = 0`   (`s = 2`),

for every requested precision `m`:

* `example_point`: `1 ≤ 1`, `3` is prime, `par 3 = 1`, `gcd(1, 3) = 1`, `1 ≤ 1 < 2 ≤ 3·1`,
  `0 ≤ 2·(1·0)`, `0 ≤ 0 + 8`;
* `mellin_against_twisted_example`: the identity at this point, with no hypothesis, in the empty
  context (the precision `m` is any term of the free variable).

So the statement of `mellin_against_twisted_concrete` is not vacuous through its hypotheses.

Not proved here: whether the source `decaySource` has a nonzero prime row below its cutoff at this point
(that the quadrature `Q_d` is not the empty sum) is `DecayGridMass`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayGridExample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalFiniteSum (sum)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count)
open DecayGridConcrete (decayGrid decayPrecision decayPoint mellin_against_twisted_concrete)
open DecayScheduleFeasible (decayCutoff)
open MellinBridgePower (mellinPoint atomFactor)
open MellinTwistModel (twistedCharacterSum)
open MellinTwistPrincipal (principalName)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinPrimeTranspose (nodeBody)
open PrimeWindowTowerCharactersSum (characterSum)
open QuadraticRightBoxGrid (centeredVertex)
open TwistScheduleSmall (twistStage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `par 3 = 1`. -/
theorem par_three : Γ ⊢[PRAAx] par (succ two : PTm n) ≐ one := by
  have p1 : Γ ⊢[PRAAx] par (one : PTm n) ≐ one :=
    (par_succ zero).eqTrans ((congrMonus (.eqRefl one) par_zero).eqTrans (monus_zero one))
  have p2 : Γ ⊢[PRAAx] par (two : PTm n) ≐ zero :=
    (par_succ one).eqTrans ((congrMonus (.eqRefl one) p1).eqTrans (monus_self one))
  exact (par_succ two).eqTrans ((congrMonus (.eqRefl one) p2).eqTrans (monus_zero one))

/-- **The nine hypotheses at `q = 1`, `d = 3`, `J = 0`, `a = 2`, `b = 1`, `H = 0`, `j = 0`.** -/
theorem example_point :
    let q : PTm n := one
    let d : PTm n := succ two
    let J : PTm n := zero
    let a : PTm n := two
    let b : PTm n := one
    let H : PTm n := zero
    let j : PTm n := zero
    Γ ⊢[PRAAx] le one q ⋏ Primes.prime d ⋏ (par d ≐ one) ⋏ (gcd q d ≐ one) ⋏ le one b ⋏ lt b a ⋏
      le a (num 3*b) ⋏ le j (two*(b*H)) ⋏ le H (J+num 8) := by
  intro q d J a b H j
  exact .andI (le_refl _) (.andI PhiTwo.prime_three (.andI par_three (.andI (PowerResidue.gcd_one_left _)
    (.andI (le_refl _) (.andI (le_refl _) (.andI (show Γ ⊢[PRAAx] le (two : PTm n) (num 3*one) by ipra_le!) (.andI (zero_le _) (zero_le _))))))))

/-- **The concrete twisted identity at an explicit point, with no hypothesis.** -/
theorem mellin_against_twisted_example (m : PTm 1) :
    let q : PTm 1 := one
    let d : PTm 1 := succ two
    let J : PTm 1 := zero
    let a : PTm 1 := two
    let b : PTm 1 := one
    let H : PTm 1 := zero
    let j : PTm 1 := zero
    let g := decayGrid q d a b j H m
    let E := decayCutoff q b b m
    let r₀ := binaryLength (b*b*(b*b))+succ m
    let r := decayPrecision q d a b j H m
    let k := twistStage r q d J b
    let I := atomFactor (mellinPoint a b j (b*H) b) (b*b)
    let z := centeredVertex J b H a j
    ([] : List (Fm PTm 1)) ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (sum (nodeBody g (decayPoint q d a b j H m) (mellinPoint a b j (b*H) b) (b*b))
          (panels g (pw E b) (var 0)) (var 0)))
      (qmul I (qsub (qadd (characterSum q J k z) (principalName q a b j H r₀)) (twistedCharacterSum q d J k z)))
      one (unit m) := by
  intro q d J a b H j
  have h := example_point (Γ := ([] : List (Fm PTm 1)))
  exact mellin_against_twisted_concrete q d J a b H j m h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁
    h.andE₂.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayGridExample
