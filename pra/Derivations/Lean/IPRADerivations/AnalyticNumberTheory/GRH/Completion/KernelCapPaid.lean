import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelCapWindow

/-!
# The kernel clock pays the kernel guard; the normalised stage-zero mass with no kernel hypothesis

Notation of `KernelCapWindow` and `DensityUpperJoin`: the anchored stage zero
`joinStage g s₀ c T P` at the datum `(0, x)`, its window `N₀ = stageWindow g s₀ c T P x`, the cost
`cost_i = nodeCost(joinStage, i, (0, x))` of its node `i` and the kernel guard `cost_i ≤ 2^q` for
`i < N₀`, `q` the kernel clock.

## The kernel clock is free

The kernel clock of `joinStage g s₀ c T P` is the kernel clock of `g`: no grid of the join
construction touches the field `kernelClock`, and neither the nodes, the kernel exponent `J/W`
nor the window `N₀` read it (identities of programs, checked by `show`). So the cost sum

  `S(x) = ∑_(i<N₀(x)) cost_i`        (`capSum`, a program `capRaise` of the datum)

is computed from `g` and the raised grid `capGrid g s₀ c T P = g` with
`kernelClock := kernelClock(g) + capRaise` has the same nodes, exponent, window and costs, and the
kernel clock `q(x) + S(x)`. Since `cost_i ≤ S < 2^S ≤ 2^(q+S)` the guard is paid.

## Results (arbitrary terms, arbitrary context)

* `stage_cost_at`, `cap_raise_at`: readings of the programs;
* `node_paid`: `cost_i ≤ 2^(q + S)` for `i < N₀` on the raised grid;
* `cap_guard_paid`: the kernel guard of the anchored stage zero of the raised grid on its window;
* `kernel_cap_paid`: **the kernel cap `|κ_i| ≤ 4` on the window `N₀` of the anchored stage zero of
  the raised grid**, from `w ≥ 1`, `v ≥ 1` only;
* `norm_mass_upper_paid`: `DensityUpperJoin.norm_mass_upper_at` on the raised grid with the kernel
  cap discharged (`K = 4`): from the source hypotheses (i) of
  `NormalisedJoinTop.normalised_join_contradiction` on the raised grid (verbatim) and `w ≥ 1`, the
  normalised stage-zero mass with the normalisation `massNorm (capGrid …) s₀ c T P 4` is at most `1`.

Not proved here: `hw : 1 ≤ kernelDenominator(g)(x)` is an explicit hypothesis (as in
`NormalisedJoinTop`); the source hypotheses `srcF`, `srcG`, `unitAtNodes`, `scalar`, `hv` of
`norm_mass_upper_at` remain, stated for the raised grid.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelCapPaid

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (bounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open NearRowsBlockGrid (lift liftInputs)
open NearRowsCofinal (guardRows scalarAtCutoff)
open ContinuationAssembly (saturatedGrid)
open OneBlockRows (oneOrder)
open OneBlockJoin (joinBound joinInputs joinGrid joinStage joinWindow)
open NormalisedJoinPole (normJoinWeight)
open DensityUpperMass (kernelCap)
open DensityUpperJoin (stageWindow massNorm norm_mass_upper_at)
open KernelCapWindow (nodeCost kernelGuard kernel_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst DensityUpperJoin.stageWindow [subst_scalarAt]

/-! ### The raised kernel clock -/

/-- The cost of the node `var 0` of the anchored stage zero at the datum `var 1`. -/
def stageCostBody (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 2 :=
  nodeCost (joinStage g s₀ c T P) (var 0) (pairT zero (var 1))

/-- The cost sum `S(x) = ∑_(i<N₀(x)) cost_i`. -/
def capSum (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  ap2 (sumF (stageCostBody g s₀ c T P)) (stageWindow g s₀ c T P x) x

/-- The cost sum as a program of the datum. -/
def capRaise (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 1 := capSum g s₀ c T P (var 0)

/-- **The grid with the raised kernel clock** `q := q(g) + S`. -/
def capGrid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Grid :=
  { g with kernelClock := g.kernelClock+capRaise g s₀ c T P }

theorem stage_cost_at (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n) :
    inst2 (stageCostBody g s₀ c T P) i x = nodeCost (joinStage g s₀ c T P) i (pairT zero x) := by
  simp [stageCostBody, inst2]

theorem cap_raise_at (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    scalarAt (capRaise g s₀ c T P) x = capSum g s₀ c T P x := by
  show Syn.subst (fun _ => x) (capSum g s₀ c T P (var 0)) = _
  simp only [capSum, subst_ap2, subst_stageWindow, Syn.subst_var]

/-! ### The payment -/

/-- **One node**: `cost_i ≤ 2^(q + S)` for `i < N₀` on the raised grid. -/
theorem node_paid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (stageWindow g s₀ c T P x)) :
    Γ ⊢[PRAAx] le (nodeCost (joinStage (capGrid g s₀ c T P) s₀ c T P) i (pairT zero x))
      (unit (scalarAt (joinStage (capGrid g s₀ c T P) s₀ c T P).kernelClock (pairT zero x))) := by
  have h1 : Γ ⊢[PRAAx] le (nodeCost (joinStage g s₀ c T P) i (pairT zero x)) (capSum g s₀ c T P x) := by
    have h := term_le_sum (stageCostBody g s₀ c T P) (x := x) hi
    rw [stage_cost_at] at h
    exact h
  have h2 : Γ ⊢[PRAAx] le (capSum g s₀ c T P x) (unit (scalarAt g.kernelClock x+capSum g s₀ c T P x)) :=
    le_trans (le_trans (le_succ_self _) (RationalClosure.succ_le_two_pow _))
      (GaussianExponentialReference.unit_monotone (le_add_left _ _))
  have eq : scalarAt (g.kernelClock+capRaise g s₀ c T P) x = scalarAt g.kernelClock x+capSum g s₀ c T P x := by
    rw [← cap_raise_at]
    simp only [scalarAt, PTm.subst_add]
  have e : Γ ⊢[PRAAx] scalarAt (joinStage (capGrid g s₀ c T P) s₀ c T P).kernelClock (pairT zero x) ≐
      scalarAt (g.kernelClock+capRaise g s₀ c T P) x :=
    ActualScheduleFamily.at_stage (g.kernelClock+capRaise g s₀ c T P) zero x
  rw [eq] at e
  have h3 : Γ ⊢[PRAAx] le (nodeCost (joinStage (capGrid g s₀ c T P) s₀ c T P) i (pairT zero x))
      (capSum g s₀ c T P x) := h1
  exact le_trans h3 (le_trans h2 (GaussianExponentialReference.unit_monotone (le_congr (.eqRefl _) e.eqSymm (le_refl _))))

/-- **The kernel guard is paid** on the window of the anchored stage zero of the raised grid. -/
theorem cap_guard_paid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] kernelGuard (joinStage (capGrid g s₀ c T P) s₀ c T P) (stageWindow (capGrid g s₀ c T P) s₀ c T P x)
      (pairT zero x) := by
  show Γ ⊢[PRAAx] kernelGuard (joinStage (capGrid g s₀ c T P) s₀ c T P) (stageWindow g s₀ c T P x) (pairT zero x)
  unfold kernelGuard
  refine .allI (.impI ?_)
  have hi : (lt (var 0) (Syn.shift (stageWindow g s₀ c T P x)) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (stageWindow g s₀ c T P (Syn.shift x)) := by
    have e : (Syn.shift (stageWindow g s₀ c T P x) : PTm (n+1)) = stageWindow g s₀ c T P (Syn.shift x) := by
      simp only [Syn.shift, subst_stageWindow]
    rw [← e]
    exact Prf.hyp0
  have h := node_paid g s₀ c T P (var 0) (Syn.shift x) hi
  have e2 : (Syn.shift (pairT zero x) : PTm (n+1)) = pairT zero (Syn.shift x) := by simp [Syn.shift]
  rw [e2]
  exact h

/-! ### The kernel cap and the mass with no kernel hypothesis -/

/-- **The kernel cap of the anchored stage zero of the raised grid**: `|κ_i| ≤ 4` on its window. -/
theorem kernel_cap_paid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x)) :
    Γ ⊢[PRAAx] kernelCap (joinStage (capGrid g s₀ c T P) s₀ c T P) (stageWindow (capGrid g s₀ c T P) s₀ c T P x)
      (pairT zero x) (two*two) :=
  kernel_cap (capGrid g s₀ c T P) s₀ c T P x hw hv (cap_guard_paid g s₀ c T P x)

/-- **The normalised stage-zero mass of the raised grid is at most `1`**, with the kernel cap
discharged: `norm_mass_upper_at` for `capGrid g s₀ c T P` and `K = 4`. -/
theorem norm_mass_upper_paid (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (joinGrid (capGrid g s₀ c T P) s₀ c T P) (le one M)
      (joinWindow (capGrid g s₀ c T P) s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (joinGrid (capGrid g s₀ c T P) s₀ c T P)
      (scalarAtCutoff (liftInputs (joinInputs (capGrid g s₀ c T P) s₀ c T P))
        (lift (oneOrder (saturatedGrid (capGrid g s₀ c T P) T) (joinBound (capGrid g s₀ c T P) c T P))) M)
      (joinWindow (capGrid g s₀ c T P) s₀ c T P x) x)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x)) :
    Γ ⊢[PRAAx] bounded (sum (normJoinWeight (massNorm (capGrid g s₀ c T P) s₀ c T P (two*two)) (capGrid g s₀ c T P)
      s₀ c T P) (stageWindow (capGrid g s₀ c T P) s₀ c T P x) (pairT zero x)) one one := by
  have e : scalarAt (two*two : PTm 1) x = two*two := by simp [scalarAt]
  have kc : Γ ⊢[PRAAx] kernelCap (joinStage (capGrid g s₀ c T P) s₀ c T P) (stageWindow (capGrid g s₀ c T P) s₀ c T P x)
      (pairT zero x) (scalarAt (two*two : PTm 1) x) := by
    rw [e]
    exact kernel_cap_paid g s₀ c T P x hw hv
  exact norm_mass_upper_at (capGrid g s₀ c T P) s₀ M c T P (two*two) x srcF srcG unitAtNodes scalar hv kc

#print axioms node_paid
#print axioms cap_guard_paid
#print axioms kernel_cap_paid
#print axioms norm_mass_upper_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelCapPaid
