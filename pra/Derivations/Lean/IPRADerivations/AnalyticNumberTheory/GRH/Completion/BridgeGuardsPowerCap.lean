import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ClosedFormsExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ClosedFormsLogSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinCostRow
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Foundations.PowerTactics

/-!
# An explicit bound program for the Mellin power name on a window

Notation of `ClosedFormsBarrierWindow`: a Mellin numerator `z` and denominator `B ≥ 1` (programs of
the datum `x`), the Mellin power name at the node `y = a/b`, `P(y) = y^{z/B}`, given by
`powerData (z/B + 1) B a b` (`ClosedFormsBarrierNode.mellinData`): the exponential name
(`GaussianRadiusExponentialName`) of the exponent name `E(y) = c·L(y)` with `c = coefficient(z/B + 1)
= z/B` and `L` the named positive rational logarithm, on the computed disk `U(E)`. The caps `K` of
`ClosedFormsBarrierWindow.barrier_window` (`powerCap`) and of `ClosedFormsLogSum` (`logGuards`) are
bounds on the computed disk `U(powerF, …)` of this name, i.e. on the bound program of the name, not
on its samples.

## Results (arbitrary terms, arbitrary context)

With `Λ(T) = radius(1, T) = (T + 1) + 25` the compact cap of the named logarithm on `[1, T]`
(`GaussianCompactLogarithmBounds.sample_bound`):

* `coefficient_bound`: `|z/B| ≤ R` from `|z| ≤ R·B`;
* `exponent_sample_bound`: every sample of `E` at `y = a/b ∈ [1, T]` has modulus at most `R·Λ(T)`;
* `exponent_radius_le`: the disk of `E` is `U(E) ≤ 2·R·Λ(T) + 2` (`MellinCostRow.radius_le`);
* `power_bound_program`: **`U(powerF, powerData(z/B + 1, B, a, b)) ≤ powerCapBound R T =
  2·3^{2·R·Λ(T)+2} + 2`** for `1 ≤ b ≤ a ≤ T·b` and `|z| ≤ R·B`: the zeroth sample of the
  exponential name has modulus at most `3^{U(E)}`
  (`GaussianCyclicExponentialSamples.exponential_bound`);
* `node_cap`, `window_power_cap`: the cap `capAt` at every node `a_i = b + o + i` with `a_i ≤ T·b`, and
  `powerCap g z B N x (powerCapBound R T)` for the window `i < N` from `start + N ≤ T·b`;
* `log_guards_window`: `logGuards g z B N x (powerCapBound R T)` from the same guards and the one
  harmonic horizon at the right end, `m·((a₀ + N) + b) ≤ H` (`m` the mesh, `H` the horizon);
* `barrier_window_capped`: `ClosedFormsExponent.barrier_window_explicit` with its cap discharged
  (`K = powerCapBound Rz T`, `Rz` a disk radius of `z`).

The bound is a program of `R` (a disk radius of the Mellin exponent `z/B`, so `|s| ≤ R` for
`z/B = −s`) and the window length `T` alone, uniform in the node, the grid clock and the clocks.

Not proved here: nothing is open. The remaining hypotheses are checkable guards: the disk
`source z R B 1` of the Mellin numerator (`|z| ≤ R·B`, `1 ≤ B`), the compact endpoint
`a₀ + N ≤ T·b`, and for `log_guards_window` the harmonic horizon at the right end.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BridgeGuardsPowerCap

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (coefficient powerF powerData powerExponentF powerExponentData powerRadius
  powerClock power_exponent_at power_input)
open GaussianEulerExponentCompactBounds (source)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalHorner (ofGaussian ofGaussian_canonical)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalSyntheticDivision (qone)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen nodeNum meshScale)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ClosedFormsBarrierSum (start start_node)
open ClosedFormsBarrierWindow (capAt powerCap)
open ClosedFormsLogSum (logGuards logGuardAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The bound program -/

/-- The compact cap `Λ(T)` of the named logarithm on `[1, T]`. -/
def logCap (T : PTm n) : PTm n := GaussianCompactLogarithmBounds.radius one T

/-- The disk bound `2·R·Λ(T) + 2` of the exponent name `c·L`. -/
def exponentCap (R T : PTm n) : PTm n := two*(R*logCap T)+two

/-- **The bound program of the Mellin power name**: `2·3^{exponentCap R T} + 2`. -/
def powerCapBound (R T : PTm n) : PTm n := two*pw (num 3) (exponentCap R T)+two

ipra_subst logCap [GaussianCompactLogarithmBounds.subst_radius]
ipra_subst exponentCap [subst_logCap]
ipra_subst powerCapBound [subst_exponentCap,pw,subst_ap2,PTm.subst_num]

/-- `coefficient(z/B + 1) = z/B` (restated: private in `PrimeRemainderMellinPowerSum`). -/
theorem shifted_coefficient (z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] coefficient (shifted z B) B ≐ ofGaussian z B :=
  (GaussianEulerIntegrationByPartsParameterShift.shifted_coefficient z B hB).eqTrans
    ((GaussianReciprocalHorner.qadd_commutative _ _).eqTrans
      (GaussianRationalLinearProduct.add_sub_right qone (ofGaussian z B) (ofGaussian_canonical _ _ hB)))

/-- `|z/B| ≤ R` from `|z| ≤ R·B`. -/
theorem coefficient_bound (z R B : PTm n) (hz : Γ ⊢[PRAAx] source z R B one) :
    Γ ⊢[PRAAx] bounded (coefficient (shifted z B) B) R one :=
  bound_congr (shifted_coefficient z B hz.andE₁).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianGammaEulerHead.fraction_disk z R B hz.andE₁ hz.andE₂.andE₂)

/-- Every sample of the exponent name `c·L(a/b)` has modulus at most `R·Λ(T)`. -/
theorem exponent_sample_bound (p z R B a b T : PTm n) (hz : Γ ⊢[PRAAx] source z R B one)
    (hd : Γ ⊢[PRAAx] GaussianCompactLogarithmBounds.domain a b one T) :
    Γ ⊢[PRAAx] bounded (ap2 powerExponentF p (powerExponentData (shifted z B) B a b)) (R*logCap T) one :=
  bound_congr (power_exponent_at p (shifted z B) B a b).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one (coefficient_bound z R B hz)
      (GaussianCompactLogarithmBounds.sample_bound (powerClock p (shifted z B) B a b) a b one T (le_refl one) hd))

/-- The computed disk of the exponent name: `U(E) ≤ 2·R·Λ(T) + 2`. -/
theorem exponent_radius_le (z R B a b T : PTm n) (hz : Γ ⊢[PRAAx] source z R B one)
    (hd : Γ ⊢[PRAAx] GaussianCompactLogarithmBounds.domain a b one T) :
    Γ ⊢[PRAAx] le (powerRadius (shifted z B) B a b) (exponentCap R T) :=
  MellinCostRow.radius_le powerExponentF (powerExponentData (shifted z B) B a b) (R*logCap T)
    (exponent_sample_bound zero z R B a b T hz hd)

/-- **The bound program of the Mellin power name** at a node `a/b ∈ [1, T]`. -/
theorem power_bound_program (z R B a b T : PTm n) (hz : Γ ⊢[PRAAx] source z R B one)
    (hd : Γ ⊢[PRAAx] GaussianCompactLogarithmBounds.domain a b one T) :
    Γ ⊢[PRAAx] le (GaussianNameBounds.U powerF (powerData (shifted z B) B a b)) (powerCapBound R T) :=
  MellinCostRow.radius_le powerF (powerData (shifted z B) B a b) (pw (num 3) (exponentCap R T))
    (GaussianCoefficientNameBounds.bounded_radius_mono_one
      (pw_le_pw_exp (Common.one_le_succ (num 2)) (exponent_radius_le z R B a b T hz hd))
      (GaussianCyclicExponentialSamples.exponential_bound powerExponentF (powerRadius (shifted z B) B a b)
        (powerExponentData (shifted z B) B a b) zero
        (power_input (shifted z B) B a b (.andI hz.andE₁ hd.andE₁))))

/-! ### The window -/

/-- The compact domain of a grid node `a_i ≤ T·b`. -/
theorem node_domain (g : Grid) (T i x : PTm n) (hT : Γ ⊢[PRAAx] le (nodeNum g i x) (T*nodeDen g x)) :
    Γ ⊢[PRAAx] GaussianCompactLogarithmBounds.domain (nodeNum g i x) (nodeDen g x) one T := by
  have hb : Γ ⊢[PRAAx] le one (nodeDen g x) := unit_positive _
  have hba : Γ ⊢[PRAAx] le (nodeDen g x) (nodeNum g i x) := le_add_right _ _
  exact .andI (.andI (le_trans hb hba) hb) (.andI (le_congr (.eqRefl _) (one_mul _).eqSymm hba) hT)

/-- **The cap at one node.** -/
theorem node_cap (g : Grid) (z B : PTm 1) (R T i x : PTm n)
    (hz : Γ ⊢[PRAAx] source (scalarAt z x) R (scalarAt B x) one)
    (hT : Γ ⊢[PRAAx] le (nodeNum g i x) (T*nodeDen g x)) :
    Γ ⊢[PRAAx] capAt g z B i x (powerCapBound R T) :=
  power_bound_program (scalarAt z x) R (scalarAt B x) (nodeNum g i x) (nodeDen g x) T hz (node_domain g T i x hT)

/-- A node of the window `i < N` is at most the right end `a₀ + N`. -/
theorem node_le_end (g : Grid) (N i x : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (nodeNum g i x) (start g x+N) :=
  le_congr (start_node g i x) (.eqRefl _) (add_le_add_left (start g x) (le_of_lt hi))

/-- **The cap over the window**: `powerCap g z B N x (powerCapBound R T)`. -/
theorem window_power_cap (g : Grid) (z B : PTm 1) (R T N x : PTm n)
    (hz : Γ ⊢[PRAAx] source (scalarAt z x) R (scalarAt B x) one)
    (ht : Γ ⊢[PRAAx] le (start g x+N) (T*nodeDen g x)) :
    Γ ⊢[PRAAx] powerCap g z B N x (powerCapBound R T) := by
  unfold powerCap
  refine .allI (.impI ?_)
  have hz' : Γ.map Fm.shift ⊢[PRAAx] source (scalarAt z (Syn.shift x)) (Syn.shift R) (scalarAt B (Syn.shift x)) one := by
    simpa [Fm.shift,Syn.shift,subst_scalarAt,GaussianEulerExponentCompactBounds.subst_source] using hz.shift
  have ht' : Γ.map Fm.shift ⊢[PRAAx] le (start g (Syn.shift x)+Syn.shift N) (Syn.shift T*nodeDen g (Syn.shift x)) := by
    simpa [Fm.shift,Syn.shift,subst_scalarAt,start,nodeDen] using ht.shift
  have node := node_cap g z B (Syn.shift R) (Syn.shift T) (var 0) (Syn.shift x) hz'.wk
    (le_trans (node_le_end g (Syn.shift N) (var 0) (Syn.shift x) Prf.hyp0) ht'.wk)
  simpa only [Syn.shift,subst_powerCapBound] using node

/-- **The node guards of the log sum** from the disk, the compact endpoint and the horizon at the
right end. -/
theorem log_guards_window (g : Grid) (z B : PTm 1) (R T N x : PTm n)
    (hz : Γ ⊢[PRAAx] source (scalarAt z x) R (scalarAt B x) one)
    (ht : Γ ⊢[PRAAx] le (start g x+N) (T*nodeDen g x))
    (hH : Γ ⊢[PRAAx] le (RationalHarmonicInterval.horizon (start g x+N) (nodeDen g x) (meshScale g x))
      (scalarAt g.source.horizon x)) :
    Γ ⊢[PRAAx] logGuards g z B N x (powerCapBound R T) := by
  unfold logGuards
  refine .allI (.impI ?_)
  have hz' : Γ.map Fm.shift ⊢[PRAAx] source (scalarAt z (Syn.shift x)) (Syn.shift R) (scalarAt B (Syn.shift x)) one := by
    simpa [Fm.shift,Syn.shift,subst_scalarAt,GaussianEulerExponentCompactBounds.subst_source] using hz.shift
  have ht' : Γ.map Fm.shift ⊢[PRAAx] le (start g (Syn.shift x)+Syn.shift N) (Syn.shift T*nodeDen g (Syn.shift x)) := by
    simpa [Fm.shift,Syn.shift,subst_scalarAt,start,nodeDen] using ht.shift
  have hH' : Γ.map Fm.shift ⊢[PRAAx] le (RationalHarmonicInterval.horizon (start g (Syn.shift x)+Syn.shift N)
      (nodeDen g (Syn.shift x)) (meshScale g (Syn.shift x))) (scalarAt g.source.horizon (Syn.shift x)) := by
    simpa [Fm.shift,Syn.shift,subst_scalarAt,start,nodeDen,meshScale,RationalHarmonicInterval.horizon,
      PrimeRemainderDyadicCutoffBound.meshFactor] using hH.shift
  have hend := node_le_end (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) g (Syn.shift N) (var 0) (Syn.shift x)
    Prf.hyp0
  have cap := node_cap g z B (Syn.shift R) (Syn.shift T) (var 0) (Syn.shift x) hz'.wk (le_trans hend ht'.wk)
  have hor : lt (var 0) (Syn.shift N) :: Γ.map Fm.shift ⊢[PRAAx]
      le (RationalHarmonicInterval.horizon (nodeNum g (var 0) (Syn.shift x)) (nodeDen g (Syn.shift x))
        (meshScale g (Syn.shift x))) (scalarAt g.source.horizon (Syn.shift x)) :=
    le_trans (mul_le_mul_left (meshScale g (Syn.shift x)) (add_le_add_right (nodeDen g (Syn.shift x)) hend)) hH'.wk
  have both : lt (var 0) (Syn.shift N) :: Γ.map Fm.shift ⊢[PRAAx]
      logGuardAt g z B (var 0) (Syn.shift x) (powerCapBound (Syn.shift R) (Syn.shift T)) := .andI cap hor
  simpa only [Syn.shift,subst_powerCapBound] using both

/-- **The barrier quadrature in closed form, with the cap discharged.** -/
theorem barrier_window_capped (g : Grid) (p z B : PTm 1) (p' R Rz T r N x : PTm n)
    (hzc : Γ ⊢[PRAAx] source (scalarAt z x) Rz (scalarAt B x) one)
    (hclk : Γ ⊢[PRAAx] ClosedFormsBarrierWindow.clockGuard g p p' r x)
    (sep : Γ ⊢[PRAAx] GaussianNamedDifferenceQuotient.separated
      (ClosedFormsExponent.targetNum (scalarAt z x) (scalarAt B x) (ClosedFormsBarrierWindow.nearJ g x))
      (ClosedFormsExponent.targetDen (scalarAt B x) (ClosedFormsBarrierWindow.nearJ g x)))
    (hc : Γ ⊢[PRAAx] source
      (shifted (ClosedFormsExponent.targetNum (scalarAt z x) (scalarAt B x) (ClosedFormsBarrierWindow.nearJ g x))
        (ClosedFormsExponent.targetDen (scalarAt B x) (ClosedFormsBarrierWindow.nearJ g x))) R
      (ClosedFormsExponent.targetDen (scalarAt B x) (ClosedFormsBarrierWindow.nearJ g x)) one)
    (ht : Γ ⊢[PRAAx] le (start g x+N) (T*nodeDen g x))
    (small : Γ ⊢[PRAAx] le (R+one) (start g x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x+scalarAt g.gridClock x) p') :
    Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded (GaussianRationalFiniteSum.sum (ClosedFormsBarrierSum.barrierTerm g p z B) N x)
      (GaussianRationalHorner.qmul ClosedFormsBarrierSum.twoPoint
        (PrimeRemainderMellinPowerSum.primitiveDiff p'
          (ClosedFormsExponent.targetNum (scalarAt z x) (scalarAt B x) (ClosedFormsBarrierWindow.nearJ g x))
          (ClosedFormsExponent.targetDen (scalarAt B x) (ClosedFormsBarrierWindow.nearJ g x)) (start g x) (nodeDen g x) N))
      (N*ClosedFormsBarrierNode.valueBudget (powerCapBound Rz T)*nodeDen g x+
        two*PrimeRemainderMellinPowerSum.cost R (ClosedFormsExponent.targetDen (scalarAt B x) (ClosedFormsBarrierWindow.nearJ g x)) T*
          ClosedFormsBarrierWindow.scale g r x)
      (ClosedFormsBarrierWindow.scale g r x*nodeDen g x) :=
  ClosedFormsExponent.barrier_window_explicit g p z B p' R T r (powerCapBound Rz T) N x hzc.andE₁ hclk
    (window_power_cap g z B Rz T N x hzc ht) sep hc ht small clock

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BridgeGuardsPowerCap
