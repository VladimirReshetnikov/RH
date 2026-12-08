import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualLaplaceIteration

/-!
# The finite pole argument on the actual prime-remainder quadrature

This module composes the iteration `ActualLaplaceIteration.actual_continuation_iteration` with
the finite contradiction `ActualLaplaceStep.actual_witness_contradiction`, both at the weight and
argument programs of the dyadic Laplace quadrature of the prime remainder.

Notation as in `ActualLaplaceIteration`: stage programs `Nw`, `Dg`, `G`, `Bc : PTm 3`, demand
transformer `D : PR 3`, number of stages `T`, final demand `P`, and
`p₀ = BackwardDemand.horizon D T P 0 x` the demand computed backwards for the stage zero. At the
last stage write `N = Nw(T,P,x)`, `d = Dg(T,P,x)`, `C = G(T,P,x)`.

* `base_of_disk`: an agreement `2^-p` of the window of the stage zero with its germ on the inner
  disk `|z| ≤ 1/8` gives the initial observation of the iteration at the demand `p`.
* `final_disk_agreement`: under the stage inputs and the initial agreement at the demand `p₀`,
  the window of the stage `T` agrees with its germ within `2^-(P ∸ (d+1))` on the inner disk.
* `actual_pole_contradiction`: if moreover the germ of the stage `T` has canonical coefficients
  and a cap `B` on the disk of radius four, `5(d+1) ≤ P`, the density inputs hold at the stage
  `T`, and one phase-modulated quadrature of the window of the stage `T` (phases of norm at most
  one, Taylor order `d+1`) has a certified lower bound `2(B+1)+1`, then every formula `φ` is
  derivable.

Not proved here (the complete list of remaining inputs of `actual_pole_contradiction`):

* density: `sourceReady g (t,x)` and `nearRows g (Nw(t,D(t,k,x),x)) (t,x)` at the stages
  `t < T` (inside `actualStageInputs`), and at the stage `T` for the window `N`;
* germ and analytic inputs: the conjuncts of `actualStageInputs` on the germs and on the two
  chart overlaps; the initial agreement right of the pole at the demand `p₀` with the length of
  the germ of the stage zero; length, canonical coefficients and cap of the germ of the stage `T`;
* the pole test: the bound of the phases and the lower bound `witness`;
* arithmetic guards on the abstract schedule: the five guards of `actualStageInputs` and
  `5(d+1) ≤ P`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ActualLaplacePole

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open ActualLaplaceFloor (near_prefix)
open ActualLaplaceIteration (actualStageInputs actual_continuation_iteration five_payment)
open ActualLaplaceStep (actual_witness_contradiction)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotIteration (rows_window_congr stageObservation)
open FinitePolePilotTransfer (coefficientRows coefficients_of_disk disk_of_coefficients)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody nearRows sourceReady weightBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The initial observation of the iteration from an agreement on the inner disk at the stage
zero. -/
theorem base_of_disk (g : Grid) (Nw Dg G : PTm 3) (p x : PTm n)
    (hC : Γ ⊢[PRAAx] length (inst3 G zero p x) ≐ succ (inst3 Dg zero p x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody g) (argumentBody g) (inst3 Dg zero p x) (inst3 Nw zero p x) (pairT zero x))
      (inst3 G zero p x) p) :
    Γ ⊢[PRAAx] stageObservation (weightBody g) (argumentBody g) Nw Dg G zero p x :=
  coefficients_of_disk (weightBody g) (argumentBody g) (inst3 Nw zero p x) (inst3 Dg zero p x) (pairT zero x)
    (inst3 G zero p x) p hC initial

/-- After `T` stages the window of the stage `T` agrees with its germ within `2^-(P ∸ (d+1))` on
the inner disk; the window is written `N + 0` for the consumers that split a window. -/
theorem final_disk_agreement (g : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (T P x : PTm n)
    (inputs : Γ ⊢[PRAAx] actualStageInputs g Nw Dg G Bc D T x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (BackwardDemand.horizon D T P zero x) x) ≐
      succ (inst3 Dg zero (BackwardDemand.horizon D T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody g) (argumentBody g) (inst3 Dg zero (BackwardDemand.horizon D T P zero x) x)
        (inst3 Nw zero (BackwardDemand.horizon D T P zero x) x) (pairT zero x))
      (inst3 G zero (BackwardDemand.horizon D T P zero x) x) (BackwardDemand.horizon D T P zero x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 Dg T P x))
    (hdeg : Γ ⊢[PRAAx] le (succ (inst3 Dg T P x)) P) :
    Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody g) (argumentBody g) (inst3 Dg T P x) (inst3 Nw T P x+zero) (pairT T x))
      (inst3 G T P x) (monus P (succ (inst3 Dg T P x))) := by
  let N := inst3 Nw T P x
  let d := inst3 Dg T P x
  let C := inst3 G T P x
  let y := pairT T x
  have base := base_of_disk g Nw Dg G (BackwardDemand.horizon D T P zero x) x hC₀ initial
  have obs : Γ ⊢[PRAAx] coefficientRows (weightBody g) (argumentBody g) N d y C P :=
    actual_continuation_iteration g Nw Dg G Bc D T P x inputs base
  have obs' : Γ ⊢[PRAAx] coefficientRows (weightBody g) (argumentBody g) (N+zero) d y C P :=
    rows_window_congr (weightBody g) (argumentBody g) d y C P (add_zero N).eqSymm obs
  exact disk_of_coefficients (weightBody g) (argumentBody g) (N+zero) d y C P hC hdeg obs'

/-- The finite pole argument on the actual quadrature: the iteration of the continuation up to
the stage `T`, followed by the finite contradiction with a certified lower bound for one
phase-modulated quadrature of the window of the stage `T`. -/
theorem actual_pole_contradiction (g : Grid) (phase : PTm 2) (Nw Dg G Bc : PTm 3) (D : PR 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (inputs : Γ ⊢[PRAAx] actualStageInputs g Nw Dg G Bc D T x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (BackwardDemand.horizon D T P zero x) x) ≐
      succ (inst3 Dg zero (BackwardDemand.horizon D T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody g) (argumentBody g) (inst3 Dg zero (BackwardDemand.horizon D T P zero x) x)
        (inst3 Nw zero (BackwardDemand.horizon D T P zero x) x) (pairT zero x))
      (inst3 G zero (BackwardDemand.horizon D T P zero x) x) (BackwardDemand.horizon D T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady g (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows g (inst3 Nw T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 Dg T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 Dg T P x) (succ (inst3 Dg T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (hpay : Γ ⊢[PRAAx] le (num 5*succ (inst3 Dg T P x)) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 Nw T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (weightBody g) (argumentBody g)) (inst3 Nw T P x)
        (pairT (succ (inst3 Dg T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  let N := inst3 Nw T P x
  let d := inst3 Dg T P x
  let C := inst3 G T P x
  let y := pairT T x
  have pay := five_payment (succ d) P hpay
  have agreement := final_disk_agreement g Nw Dg G Bc D T P x inputs hC₀ initial hC pay.andE₁
  have near : Γ ⊢[PRAAx] nearRows g (N+zero) y :=
    near_prefix g (N+zero) N y (le_congr (add_zero N).eqSymm (.eqRefl _) (le_refl N)) hn
  exact actual_witness_contradiction g phase N zero d y C B (monus P (succ d)) φ hs near hC hcan germ agreement
    pay.andE₂ hc witness

#print axioms final_disk_agreement
#print axioms actual_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ActualLaplacePole
