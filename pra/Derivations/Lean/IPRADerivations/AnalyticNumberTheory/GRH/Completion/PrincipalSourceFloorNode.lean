import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalAllModuliRealReport

/-!
# The principal node test is a guarded floor on the stored source polynomial

The node test `CountedDiskPrincipalAllModuliRealReport.computedPowerNode q J L S H j u` of the
principal report is a chain of thirteen implications that ends in the raw sample floor
`CountedDiskPrincipalRawReport.nodeFloor q J L S H j u`. This module writes the chain out
(`paidGuards`, `computed_power_node_eq`) and proves, for arbitrary terms in an arbitrary context:

* `node_floor_of_source_floor`: at an eligible node (`Eligible`: the guards of
  `CountedDiskPrincipalRawReport.paysNodeFloor`), the lower bound `|P(z)| ≥ 3/2^(m+2)` for the
  stored source polynomial `P = source q J (reportSplitStage q J L + 1)` at the chart point
  `z = chartPoint (vertexCenter J S H j) u`, with `m = meshExponent q J L` (`sourceFloorAt`),
  gives the raw sample floor. The comparison of the raw sample with `P(z)` and the transfer of the
  margin are the existing `eligible_node_comparison` and `raw_floor_from_source`.
* `node_of_source_floor`: the same lower bound, derived under the thirteen guards, gives the node
  test `computedPowerNode`.

With `a/b` the real part of the point `s` that `z` represents (`a = realNumerator (anchor J) z`,
`b = rawDen z`) and `h` the absolute value of its cleared imaginary numerator, the guards say, in
the order of the chain:

1. `outsideComputedPower`: `q < 2`, or `b ≤ a`, or `b < W_p h` with the prime-power width `W_p`,
   or the computed least-prime-factor power differs from `q` and the height-zero raw center has
   norm below `1/16`;
2. `outsideActiveFixed`: `b ≤ a` or `b < W_f h` with the all-modulus width `W_f`;
3. `2a < b`, or `b ≤ a`, or `b < widthAt q J · h`, or the projected real raw sample has norm below
   `1/32`;
4. `D a + b < D b`: the real part is strictly left of `1 - 1/D`, `D = stripDenominator q J H`;
5. outside the paid off-axis neighbourhood of the row center (`CountedDiskPrincipalOrdinateBand`);
6. outside the uniform disk about the pole (`CountedDiskPrincipalUniformPole`);
7. `R a < (R+1) b`: real part below `1 + 1/R`, `R` the cofinal Euler rate;
8. `a ≤ b`, or the mesh exponent is below the bit cost of the Euler rate of `a/b`;
9. `4a < 5b`: real part below `5/4`;
10. outside the pole collar (`CountedDiskPrincipalPoleCollar`);
11. off the real axis, or `a < b`, or `(a-b) 2^(m+1) < b`;
12. outside the relative-width neighbourhood of the real axis to the right of the pole;
13. outside the disk about the row center on the line of real part two.

Not proved here: the lower bound on the source polynomial. It is the hypothesis `floor` of
`node_floor_of_source_floor` and of `node_of_source_floor`. The eligibility of a node is a
hypothesis here as well; `PrincipalSourceFloorEligible` derives it at the nodes of the report scan.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalSourceFloorNode

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalAllModuliRealReport (computedPowerNode outsideComputedPower outsideActiveFixed)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator)
open CountedDiskPrincipalClearanceGrid (mesh)
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalMeshComparator (eligible_node_comparison raw_floor_from_source)
open CountedDiskPrincipalPhysicalOrdinate (stripDenominator)
open CountedDiskPrincipalRawReport (nodeFloor)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (evaluate)
open GaussianRationalL1 (rawDen)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open PrincipalTaylorSplit (source)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ}

/-! ### The floor on the source polynomial -/

/-- The source floor at a node: `|P(z)| ≥ 3/2^(m+2)`, where `P` is the stored source polynomial at
the stage `reportSplitStage q J L + 1`, `z` is the chart point of the signed sample `u` in the
chart of row `j`, and `m = meshExponent q J L`. This is the hypothesis `hsource` of
`CountedDiskPrincipalMeshComparator.raw_floor_from_source` at the point that
`eligible_node_comparison` uses. -/
def sourceFloorAt (q J L S H j u : PTm n) : Fm PTm n :=
  let z := chartPoint (vertexCenter J S H j) u
  lower (evaluate (source q J (succ (reportSplitStage q J L))) z) (num 3)
    (unit (meshExponent q J L+two))

/-- An eligible node: the guards of `CountedDiskPrincipalRawReport.paysNodeFloor`. The modulus is
positive, the length is at least eight, the grid denominator is positive, the height is at most
`J + 8`, the column lies in `S ≤ 2i` and `i ≤ 4S`, the row in `j ≤ 2HS`, the sample `u` is in the
unit disk and within `(M+B)/(BM)` of the vertex query, `M` the clearance mesh and
`B = 2^(separationPrecision L)`. -/
structure Eligible (Δ : List (Fm PTm n)) (q J L S H i j u : PTm n) : Prop where
  hq : Δ ⊢[PRAAx] le one q
  hL : Δ ⊢[PRAAx] le (num 8) L
  hS : Δ ⊢[PRAAx] le one S
  hH : Δ ⊢[PRAAx] le H (J+num 8)
  hl : Δ ⊢[PRAAx] le S (two*i)
  hr : Δ ⊢[PRAAx] le i (num 4*S)
  hj : Δ ⊢[PRAAx] le j (two*(H*S))
  hu : Δ ⊢[PRAAx] bounded u one one
  near : Δ ⊢[PRAAx] distanceBounded (vertexQuery S i) u
    (mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)+
      unit (separationPrecision L))
    (unit (separationPrecision L)*
      mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L))

/-- Eligibility passes to a larger context. -/
theorem Eligible.weaken {Δ Θ : List (Fm PTm n)} {q J L S H i j u : PTm n}
    (e : Eligible Δ q J L S H i j u) (sub : Δ ⊆ Θ) : Eligible Θ q J L S H i j u :=
  ⟨e.hq.weaken sub, e.hL.weaken sub, e.hS.weaken sub, e.hH.weaken sub, e.hl.weaken sub,
    e.hr.weaken sub, e.hj.weaken sub, e.hu.weaken sub, e.near.weaken sub⟩

/-- At an eligible node the source floor gives the raw sample floor: the raw sample is within
`2/2^(m+3)` of the source value, and `3/2^(m+2) - 2/2^(m+3) = 1/2^(m+1)`. -/
theorem node_floor_of_source_floor {Δ : List (Fm PTm n)} (q J L S H i j u : PTm n)
    (e : Eligible Δ q J L S H i j u) (floor : Δ ⊢[PRAAx] sourceFloorAt q J L S H j u) :
    Δ ⊢[PRAAx] nodeFloor q J L S H j u :=
  raw_floor_from_source q J L _ _ floor
    (eligible_node_comparison q J L S H i j u e.hq e.hL e.hS e.hH e.hl e.hr e.hj e.hu e.near)

/-! ### The guards of the node test -/

/-- The thirteen guards of `computedPowerNode`, outermost first. Each says that the node is outside
a region in which the raw sample floor is already derived. -/
def paidGuards (q J L S H j u : PTm n) : List (Fm PTm n) :=
  let z := chartPoint (vertexCenter J S H j) u
  let a := realNumerator (anchor J) z
  let b := rawDen z
  let D := stripDenominator q J H
  [outsideComputedPower q J L z,
    outsideActiveFixed q J z,
    CountedDiskPrincipalNearRealReport.outsideBand q J z ⋎
      CountedDiskPrincipalNearRealReport.smallCenter q J L z,
    lt (D*a+b) (D*b),
    CountedDiskPrincipalOrdinateBand.outsideBand q J L S H j u,
    CountedDiskPrincipalUniformPole.outsidePole q J z,
    CountedDiskPrincipalRealBand.outsideCofinalStrip q J L z,
    CountedDiskPrincipalRealBand.outsideRate q J L z,
    lt (num 4*a) (num 5*b),
    CountedDiskPrincipalPoleCollar.outsidePole q J L z,
    CountedDiskPrincipalRealBand.outsideAxis q J L z,
    CountedDiskPrincipalRealBand.outsideBand q J L z,
    CountedDiskPrincipalRealBand.outsideEdge q J L S H j u]

/-- The implication chain `g₁ ⟶ g₂ ⟶ … ⟶ φ`. -/
def guarded (gs : List (Fm PTm n)) (φ : Fm PTm n) : Fm PTm n :=
  gs.foldr (fun g ψ => Fm.imp g ψ) φ

/-- The node test is literally the raw sample floor under the thirteen guards. -/
theorem computed_power_node_eq (q J L S H j u : PTm n) :
    computedPowerNode q J L S H j u =
      guarded (paidGuards q J L S H j u) (nodeFloor q J L S H j u) :=
  rfl

/-- A derivation under a list of guards gives the implication chain. -/
theorem guarded_of_context (φ : Fm PTm n) :
    ∀ (gs Δ : List (Fm PTm n)), ((gs ++ Δ) ⊢[PRAAx] φ) → (Δ ⊢[PRAAx] guarded gs φ)
  | [], _, h => h
  | g :: gs, Δ, h =>
    .impI (guarded_of_context φ gs (g :: Δ) (h.weaken (by
      intro ψ hψ
      simp only [List.cons_append, List.mem_append, List.mem_cons] at hψ ⊢
      rcases hψ with hψ | hψ | hψ
      · exact Or.inr (Or.inl hψ)
      · exact Or.inl hψ
      · exact Or.inr (Or.inr hψ))))

/-- The implication chain gives the derivation under the guards. -/
theorem context_of_guarded (φ : Fm PTm n) :
    ∀ (gs Δ : List (Fm PTm n)), (Δ ⊢[PRAAx] guarded gs φ) → ((gs ++ Δ) ⊢[PRAAx] φ)
  | [], _, h => h
  | g :: gs, Δ, h =>
    (context_of_guarded φ gs (g :: Δ) (h.wk.impE Prf.hyp0)).weaken (by
      intro ψ hψ
      simp only [List.cons_append, List.mem_append, List.mem_cons] at hψ ⊢
      rcases hψ with hψ | hψ | hψ
      · exact Or.inr (Or.inl hψ)
      · exact Or.inl hψ
      · exact Or.inr (Or.inr hψ))

/-- **Node reduction.** At an eligible node, the source floor derived under the thirteen guards
gives the node test of the principal report. -/
theorem node_of_source_floor {Δ : List (Fm PTm n)} (q J L S H i j u : PTm n)
    (e : Eligible Δ q J L S H i j u)
    (floor : (paidGuards q J L S H j u ++ Δ) ⊢[PRAAx] sourceFloorAt q J L S H j u) :
    Δ ⊢[PRAAx] computedPowerNode q J L S H j u := by
  rw [computed_power_node_eq]
  exact guarded_of_context _ _ _ (node_floor_of_source_floor q J L S H i j u
    (e.weaken (List.subset_append_right _ _)) floor)

/-- The node test gives the raw sample floor under the thirteen guards, in any context. So the
node test and the guarded raw sample floor are the same statement. -/
theorem node_floor_of_node {Δ : List (Fm PTm n)} (q J L S H j u : PTm n)
    (h : Δ ⊢[PRAAx] computedPowerNode q J L S H j u) :
    (paidGuards q J L S H j u ++ Δ) ⊢[PRAAx] nodeFloor q J L S H j u := by
  rw [computed_power_node_eq] at h
  exact context_of_guarded _ _ _ h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalSourceFloorNode
