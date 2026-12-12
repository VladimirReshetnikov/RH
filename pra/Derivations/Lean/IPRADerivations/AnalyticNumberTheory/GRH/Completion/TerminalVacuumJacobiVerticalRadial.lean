import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDecayLinear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHolomorphicIncrement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSignedPhaseLinear

/-! The radial part of a vertical Jacobi step has a sign determined
by the signed Fourier index. This uses the two actual finite Gaussian
observations in the same holomorphic band. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiVerticalRadial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianEulerDecayMesh (observation observation_numerator_congr)
open GaussianEulerIntegrandName (decayPoint)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalSyntheticDivision (qone)
open TerminalVacuumJacobiDecayLinear (increasing_step_weighted decreasing_step_weighted)
open TerminalVacuumJacobiGaugeCoordinates (base radialSquare)
open TerminalVacuumJacobiHolomorphicIncrement (radial_increment)
open TerminalVacuumJacobiSignedPhaseLinear (signed)
open TerminalVacuumJacobiSummand (halfIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def step (N c f u : PTm n) := c*(num 4*N*f*u)

def stepFactor (negative : Bool) (s D : PTm n) :=
  if negative then qsub qone (decayPoint s D) else qadd qone (decayPoint s D)

def linearFactor (negative : Bool) (N c f u D : PTm n) := stepFactor negative (step N c f u) D

def minTime (negative : Bool) (A A' : PTm n) := if negative then A' else A

def lowerTime (negative : Bool) (N c H u : PTm n) (b i : ZT n) :=
  minTime negative (c*radialSquare N H b i) (c*radialSquare N H (b+ZT.ofNat u) i)

private theorem signed_change (negative : Bool) (N c H f u : PTm n) (b i : ZT n)
    (early : Γ ⊢[PRAAx] le (zabs b) H)
    (late : Γ ⊢[PRAAx] le (zabs (b+ZT.ofNat u)) H)
    (index : Γ ⊢[PRAAx] ZT.eq (halfIndex i) (signed negative f)) :
    let A := c*radialSquare N H b i
    let A' := c*radialSquare N H (b+ZT.ofNat u) i
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat A'-ZT.ofNat A) (signed negative (step N c f u)) := by
  intro A A'
  have read := ZT.toZ_eq (radial_increment N H b (ZT.ofNat u) i early late)
  have sign := ZT.toZ_eq index
  apply ZT.derive
  cases negative <;>
    simp only [A,A',step,base,signed,Bool.false_eq_true,if_false,if_true,
      ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_ofNat] at read sign ⊢ <;>
    ipra_simps <;> linear_combination 𝔞 c*read+4*𝔞 c*𝔞 N*𝔞 u*sign

private theorem read_nat {A B : PTm n} (h : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat A) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] A ≐ B :=
  (zabs_ofNat A).eqSymm.eqTrans ((zabs_congr (ZT.toZ_eq h)).eqTrans (zabs_ofNat B))

/-- The weighted radial remainder depends on the actual signed difference
of the two finite observation times. -/
theorem radial_step_of_change (negative : Bool) (q A A' s D R S : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (small : Γ ⊢[PRAAx] le s D)
    (changeTime : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat A'-ZT.ofNat A) (signed negative s))
    (hS : Γ ⊢[PRAAx] le one S)
    (weight : Γ ⊢[PRAAx] bounded (observation (minTime negative A A') D q) R S) :
    Γ ⊢[PRAAx] distanceBounded (observation A' D q)
      (qmul (observation A D q) (stepFactor negative s D))
      (R*(num 3*(s*s)*unit q+num 4*(D*D))+S*(num 20*(D*D))) (S*((D*D)*unit q)) := by
  have diff := ZT.toZ_eq changeTime
  cases negative
  · simp only [signed,Bool.false_eq_true,if_false,ZT.toZ_sub,ZT.toZ_ofNat] at diff
    have eq : Γ ⊢[PRAAx] A+s ≐ A' := read_nat (by
      apply ZT.derive
      simp only [ZT.toZ_ofNat,Q.mk_add,map_add]
      linear_combination -diff)
    have stepBound := distance_congr (observation_numerator_congr _ _ D q eq)
      (.eqRefl _) (.eqRefl _) (.eqRefl _) (increasing_step_weighted q A s D R S hD small hS weight)
    have positive := Common.one_le_mul _ _ hS
      (Common.one_le_mul _ _ (Common.one_le_mul _ _ hD hD) (unit_positive q))
    exact GaussianRationalDistanceOrder.distance_radius_mono_same positive (by ipra_le!) stepBound
  · simp only [signed,if_true,ZT.toZ_sub,ZT.toZ_neg,ZT.toZ_ofNat] at diff
    have eq : Γ ⊢[PRAAx] A'+s ≐ A := read_nat (by
      apply ZT.derive
      simp only [ZT.toZ_ofNat,Q.mk_add,map_add]
      linear_combination diff)
    have read := observation_numerator_congr _ _ D q eq
    exact distance_congr (.eqRefl _) (GaussianRationalSyntheticDivision.qmul_congr read (.eqRefl _))
      (.eqRefl _) (.eqRefl _) (decreasing_step_weighted q A' s D R S hD small hS weight)

/-- Both signs retain the radius of the smaller-time Gaussian in
the quadratic radial remainder. -/
theorem radial_step_weighted (negative : Bool) (q N c H f u D R S : PTm n) (b i : ZT n)
    (hD : Γ ⊢[PRAAx] le one D)
    (small : Γ ⊢[PRAAx] le (step N c f u) D)
    (early : Γ ⊢[PRAAx] le (zabs b) H)
    (late : Γ ⊢[PRAAx] le (zabs (b+ZT.ofNat u)) H)
    (index : Γ ⊢[PRAAx] ZT.eq (halfIndex i) (signed negative f))
    (hS : Γ ⊢[PRAAx] le one S)
    (weight : Γ ⊢[PRAAx] bounded (observation (lowerTime negative N c H u b i) D q) R S) :
    let A := c*radialSquare N H b i
    let A' := c*radialSquare N H (b+ZT.ofNat u) i
    let s := step N c f u
    Γ ⊢[PRAAx] distanceBounded (observation A' D q)
      (qmul (observation A D q) (linearFactor negative N c f u D))
      (R*(num 3*(s*s)*unit q+num 4*(D*D))+S*(num 20*(D*D))) (S*((D*D)*unit q)) := by
  intro A A' s
  exact radial_step_of_change negative q A A' s D R S hD small
    (signed_change negative N c H f u b i early late index) hS weight

/-- A sign-independent radial remainder without a geometric weight. -/
theorem radial_step (negative : Bool) (q N c H f u D : PTm n) (b i : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (small : Γ ⊢[PRAAx] le (step N c f u) D)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+ZT.ofNat u)) H)
    (index : Γ ⊢[PRAAx] ZT.eq (halfIndex i) (signed negative f)) :
    let A := c*radialSquare N H b i
    let A' := c*radialSquare N H (b+ZT.ofNat u) i
    let s := step N c f u
    Γ ⊢[PRAAx] distanceBounded (observation A' D q)
      (qmul (observation A D q) (linearFactor negative N c f u D))
      (num 6*(s*s)*unit q+num 28*(D*D)) ((D*D)*unit q) :=
  distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (one_mul _)
    (radial_step_weighted negative q N c H f u D two one b i hD small early late index (le_refl one)
      (observation_bound q (lowerTime negative N c H u b i) D hD))

#print axioms radial_step_of_change
#print axioms radial_step_weighted
#print axioms radial_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiVerticalRadial
