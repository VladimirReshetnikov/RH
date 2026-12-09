import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrincipalSourceFloorNode

/-!
# The region of the source floor at modulus one, and the floor from an excluded failure

`PrincipalSourceFloorNode.sourceFloorAt q J L S H j u` is the floor `|P(z)| ≥ 3/2^(μ+2)` of the
stored Taylor table `P = source q J (reportSplitStage q J L + 1)` at the chart point
`z = c_j + (15/8) u` (`μ = meshExponent q J L`); the node test asks for it under the thirteen
guards `PrincipalSourceFloorNode.paidGuards`. This module works at the modulus `q = 1`, for
arbitrary terms `J L S H j u` in an arbitrary context.

Notation: `s = a/b + i t` is the point that `z` represents, `a = realNumerator (anchor J) z`,
`b = rawDen z`, `h = |cleared imaginary numerator|` (so `|t| = h/b`).

Decidable form of the floor.
* `normBelow v A B` is `|v| < A/B`, the strict comparison opposite to
  `GaussianRationalLowerBounds.lower v A B`; `below_or_lower` derives `|v| < A/B ∨ |v| ≥ A/B`
  (one order comparison of naturals), `lower_below_absurd` their incompatibility, and
  `below_bounded` the weak form `|v| ≤ A/B`.
* `failedFloorAt q J L S H j u` is `|P(z)| < 3/2^(μ+2)`; `failed_or_floor` derives
  `failedFloorAt ∨ sourceFloorAt`.

The remaining region. `remainingGuards q J L S H j u` is the list of eight formulas

1. `(512 L + 33) b ≤ 1024 L a`:      `Re s ≥ 1/2 + 33/(1024 L)` (the active columns);
2. `D a + b < D b`:                   `Re s < 1 − 1/D`, `D = stripDenominator q J H`;
3. `b < W₀ h`:                        `|t| > 1/W₀`, `W₀ = 16 q³ (1 + valueCap q 0)`;
4. `b < W_J h`:                       `|t| > 1/W_J`, `W_J = 128 (1 + valueCap q J)`;
5. `CountedDiskPrincipalOrdinateBand.outsideBand`: the row ordinate is within `1/R` of zero
   (`R = 16 q (1 + valueCap q J)`), or the stage payment of the ordinate centre fails, or
   `|s − (1 + i t_j)| > 1/width q J H R`;
6. `CountedDiskPrincipalUniformPole.outsidePole`:  `|s − 1| > 1/(8 q (1 + valueCap q J))`;
7. `CountedDiskPrincipalPoleCollar.outsidePole`:   `|s − 1| > 1/(8 q (1 + lip))`;
8. `CountedDiskPrincipalRealBand.outsideEdge`:     `|s − (2 + i t_j)| > 1/(16 (1 + lip))`.

Proved at `q = 1`:
* `remaining_of_paid`: under the thirteen paid guards, in a context that derives `1 ≤ L` and the
  active abscissa bound (1), every one of the eight formulas is derivable. Guard 2
  (`outsideActiveFixed`) gives (3) and guard 3 (`outsideBand ∨ smallCenter` of the near-real
  report) gives (4): their left disjuncts `Re s ≥ 1`, `Re s < 1/2` contradict (2) and (1), and the
  failed real centre comparison `smallCenter` contradicts the floor `1/32` of the raw real sample
  at modulus one (`PrincipalRealLeftMargin.scheduled_lower`).
* `paid_of_remaining`: conversely every one of the thirteen paid guards is derivable from the
  eight formulas. Guard 1 (`outsideComputedPower`) holds by its disjunct `q < 2`; guards 7, 8, 9,
  11, 12 (`outsideCofinalStrip`, `outsideRate`, `4a < 5b`, `outsideAxis`, the relative band
  `outsideBand`) hold by `a < b`, which (2) gives. So the two lists are interderivable.
* `floor_of_exclusion`: if the failed floor together with the eight formulas derives `⊥`, the
  source floor holds under the thirteen paid guards.
* `exclusion_of_floor`: the converse, so the exclusion hypothesis is equivalent to the floor.

Not proved: the exclusion itself, that is `⊥` from `failedFloorAt` and `remainingGuards`. It is the
hypothesis `excl` of `floor_of_exclusion`. The hypotheses `hL` (`1 ≤ L`) and `act` (formula 1) are
derived at the nodes of the report scan in `RHSourceFloorActive`. Formula 8 follows from (2) in
the standard model (`Re s < 1` is at distance more than one from the line `Re s = 2`); this
implication is not derived here, and (8) is kept as a formula of the region.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHSourceFloorRegion

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalAllModuliRealReport (outsideComputedPower outsideActiveFixed)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator imaginaryPositive imaginaryNegative)
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalPhysicalOrdinate (stripDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskPrincipalUnityRealBand (widthAt)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (evaluate)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded qnormSq squaredTolerance)
open PrincipalPoleOrdinateFloor (height)
open PrincipalSourceFloorNode (paidGuards sourceFloorAt guarded guarded_of_context)
open PrincipalTaylorSplit (source)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The strict comparison of a Gaussian rational norm -/

/-- `|v| < A/B`: the strict comparison opposite to `lower v A B`. -/
def normBelow (v A B : PTm n) : Fm PTm n :=
  lt (RationalArgmin.left (qnormSq v) (squaredTolerance A B))
    (RationalArgmin.left (squaredTolerance A B) (qnormSq v))

/-- `|v| < A/B` or `|v| ≥ A/B`. -/
theorem below_or_lower (v A B : PTm n) : Γ ⊢[PRAAx] normBelow v A B ⋎ lower v A B := lt_or_le _ _

/-- `|v| ≥ A/B` and `|v| < A/B` are incompatible. -/
theorem lower_below_absurd {v A B : PTm n} (φ : Fm PTm n) (hl : Γ ⊢[PRAAx] lower v A B)
    (hb : Γ ⊢[PRAAx] normBelow v A B) : Γ ⊢[PRAAx] φ := le_lt_absurd φ hl hb

/-- `|v| < A/B` gives `|v| ≤ A/B`. -/
theorem below_bounded {v A B : PTm n} (h : Γ ⊢[PRAAx] normBelow v A B) :
    Γ ⊢[PRAAx] bounded v A B := le_of_lt h

/-- The failed source floor at a node: `|P(z)| < 3/2^(μ+2)`, with `P`, `z`, `μ` as in
`PrincipalSourceFloorNode.sourceFloorAt`. -/
def failedFloorAt (q J L S H j u : PTm n) : Fm PTm n :=
  normBelow (evaluate (source q J (succ (reportSplitStage q J L))) (chartPoint (vertexCenter J S H j) u))
    (num 3) (unit (meshExponent q J L+two))

/-- The floor comparison is decidable: failed or held. -/
theorem failed_or_floor (q J L S H j u : PTm n) :
    Γ ⊢[PRAAx] failedFloorAt q J L S H j u ⋎ sourceFloorAt q J L S H j u := below_or_lower _ _ _

/-- The floor and its failure are incompatible. -/
theorem floor_failed_absurd {q J L S H j u : PTm n} (φ : Fm PTm n)
    (floor : Γ ⊢[PRAAx] sourceFloorAt q J L S H j u)
    (failed : Γ ⊢[PRAAx] failedFloorAt q J L S H j u) : Γ ⊢[PRAAx] φ :=
  lower_below_absurd φ floor failed

/-- A failed floor is a small value: `|P(z)| ≤ 3/2^(μ+2)`. -/
theorem failed_bounded {q J L S H j u : PTm n} (failed : Γ ⊢[PRAAx] failedFloorAt q J L S H j u) :
    Γ ⊢[PRAAx] bounded (evaluate (source q J (succ (reportSplitStage q J L)))
      (chartPoint (vertexCenter J S H j) u)) (num 3) (unit (meshExponent q J L+two)) :=
  below_bounded failed

/-! ### Arithmetic of the abscissa -/

/-- `Re s < 1 − 1/D` gives `Re s < 1`. -/
theorem real_lt_of_strip (D a b : PTm n) (h : Γ ⊢[PRAAx] lt (D*a+b) (D*b)) : Γ ⊢[PRAAx] lt a b :=
  (lt_or_le a b).orE Prf.hyp0
    (le_lt_absurd _ (le_trans (mul_le_mul_left D Prf.hyp0) (le_add_right (D*a) b)) h.wk)

/-- `Re s ≥ 1/2 + 33/(1024 L)` gives `Re s ≥ 1/2`. -/
theorem half_of_active (L a b : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] le ((num 512*L+num 33)*b) ((num 1024*L)*a)) : Γ ⊢[PRAAx] le b (two*a) :=
  Common.mul_cancel_le (Common.one_le_mul _ _ (Common.one_le_succ (num 511)) hL)
    (le_congr (.eqRefl _) (by ipra_ring) (le_trans (mul_le_mul_right b (le_add_right _ _)) h))

/-- `a < b` gives `R a < (R + 1) b`. -/
theorem lt_scale_succ (R a b : PTm n) (hab : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lt (R*a) (succ R*b) := by
  have h : Γ ⊢[PRAAx] le (succ a) b := hab
  change Γ ⊢[PRAAx] le (succ (R*a)) (succ R*b); ipra_le 𝔞 R*sl h+𝔞 R+𝔞 a+sl h

/-- `a < b` gives `4a < 5b`. -/
theorem lt_four_five (a b : PTm n) (hab : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lt (num 4*a) (num 5*b) := by
  have h : Γ ⊢[PRAAx] le (succ a) b := hab
  change Γ ⊢[PRAAx] le (succ (num 4*a)) (num 5*b); ipra_le 4*sl h+𝔞 b+3

/-! ### The two near-real guards left of the line one -/

/-- Left of the line one, the fixed-width guard is `|t| > 1/W₀`. -/
theorem active_fixed_height (q J z : PTm n)
    (hab : Γ ⊢[PRAAx] lt (realNumerator (anchor J) z) (rawDen z))
    (g : Γ ⊢[PRAAx] outsideActiveFixed q J z) :
    Γ ⊢[PRAAx] lt (rawDen z) (CountedDiskPrincipalAllModuliRealBand.widthDenominator q zero*
      height (imaginaryPositive z) (imaginaryNegative z)) :=
  g.orE (le_lt_absurd _ Prf.hyp0 hab.wk) Prf.hyp0

/-- At modulus one, for `1/2 ≤ Re s < 1`, the near-real guard is `|t| > 1/W_J`: the failed real
centre comparison contradicts the floor of the raw real sample. -/
theorem near_real_height (J L z : PTm n)
    (hhalf : Γ ⊢[PRAAx] le (rawDen z) (two*realNumerator (anchor J) z))
    (hab : Γ ⊢[PRAAx] lt (realNumerator (anchor J) z) (rawDen z))
    (g : Γ ⊢[PRAAx] CountedDiskPrincipalNearRealReport.outsideBand one J z ⋎
      CountedDiskPrincipalNearRealReport.smallCenter one J L z) :
    Γ ⊢[PRAAx] lt (rawDen z) (widthAt one J*height (imaginaryPositive z) (imaginaryNegative z)) :=
  let a := realNumerator (anchor J) z
  let b := rawDen z
  let ha : Γ ⊢[PRAAx] le one a := Common.one_le_of_pos
    (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.pos_of_eq_mul
      (Common.pos_of_one_le (le_trans (raw_den_positive z) hhalf)) (.eqRefl _))
  g.orE
    ((Prf.hyp0 : _ ⊢[PRAAx] CountedDiskPrincipalNearRealReport.outsideBand one J z).orE
      (le_lt_absurd _ hhalf.wk.wk Prf.hyp0)
      ((Prf.hyp0 : _ ⊢[PRAAx] le b a ⋎
          lt b (widthAt one J*height (imaginaryPositive z) (imaginaryNegative z))).orE
        (le_lt_absurd _ Prf.hyp0 hab.wk.wk.wk) Prf.hyp0))
    (le_lt_absurd _ (PrincipalRealLeftMargin.scheduled_lower J L a b zero (b*zero) ha hab
      (le_trans hhalf (le_of_eq_add (d := num 14*a) (by ipra_ring))) (mul_zero b).eqSymm).wk
      Prf.hyp0)

/-! ### The remaining region -/

/-- The eight formulas of the remaining region, in the order of the module doc. -/
def remainingGuards (q J L S H j u : PTm n) : List (Fm PTm n) :=
  let z := chartPoint (vertexCenter J S H j) u
  let a := realNumerator (anchor J) z
  let b := rawDen z
  let h := height (imaginaryPositive z) (imaginaryNegative z)
  [le ((num 512*L+num 33)*b) ((num 1024*L)*a),
    lt (stripDenominator q J H*a+b) (stripDenominator q J H*b),
    lt b (CountedDiskPrincipalAllModuliRealBand.widthDenominator q zero*h),
    lt b (widthAt q J*h),
    CountedDiskPrincipalOrdinateBand.outsideBand q J L S H j u,
    CountedDiskPrincipalUniformPole.outsidePole q J z,
    CountedDiskPrincipalPoleCollar.outsidePole q J L z,
    CountedDiskPrincipalRealBand.outsideEdge q J L S H j u]

/-- Discharge an implication chain whose guards are all derivable. -/
theorem discharge (ψ : Fm PTm n) :
    ∀ (gs Θ : List (Fm PTm n)), (Θ ⊢[PRAAx] guarded gs ψ) → (∀ g ∈ gs, Θ ⊢[PRAAx] g) →
      (Θ ⊢[PRAAx] ψ)
  | [], _, h, _ => h
  | g :: gs, Θ, h, hs =>
    discharge ψ gs Θ ((h : Θ ⊢[PRAAx] g ⟶ guarded gs ψ).impE (hs g (List.Mem.head _)))
      (fun g' hg' => hs g' (List.Mem.tail _ hg'))

/-- **The remaining region from the paid guards, at modulus one.** -/
theorem remaining_of_paid {Δ : List (Fm PTm n)} (J L S H j u : PTm n)
    (hL : Δ ⊢[PRAAx] le one L)
    (act : Δ ⊢[PRAAx] le ((num 512*L+num 33)*rawDen (chartPoint (vertexCenter J S H j) u))
      ((num 1024*L)*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u))) :
    ∀ φ ∈ remainingGuards one J L S H j u, (paidGuards one J L S H j u ++ Δ) ⊢[PRAAx] φ := by
  let z := chartPoint (vertexCenter J S H j) u
  let a := realNumerator (anchor J) z
  let b := rawDen z
  let Θ := paidGuards one J L S H j u ++ Δ
  have up : Δ ⊆ Θ := List.subset_append_right _ _
  have G (i : Fin 13) : Θ ⊢[PRAAx] (paidGuards one J L S H j u)[i.val]'i.isLt :=
    .hyp (List.mem_append_left _ (List.getElem_mem i.isLt))
  have r1 : Θ ⊢[PRAAx] le ((num 512*L+num 33)*b) ((num 1024*L)*a) := act.weaken up
  have hab : Θ ⊢[PRAAx] lt a b := real_lt_of_strip (stripDenominator one J H) a b (G 3)
  intro φ hφ
  simp only [remainingGuards, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r1
  · exact G 3
  · exact active_fixed_height one J z hab (G 1)
  · exact near_real_height J L z (half_of_active L a b (hL.weaken up) r1) hab (G 2)
  · exact G 4
  · exact G 5
  · exact G 9
  · exact G 12

/-- **The paid guards from the remaining region, at modulus one.** -/
theorem paid_of_remaining {Δ : List (Fm PTm n)} (J L S H j u : PTm n) :
    ∀ φ ∈ paidGuards one J L S H j u, (remainingGuards one J L S H j u ++ Δ) ⊢[PRAAx] φ := by
  let z := chartPoint (vertexCenter J S H j) u
  let a := realNumerator (anchor J) z
  let b := rawDen z
  let Θ := remainingGuards one J L S H j u ++ Δ
  have G (i : Fin 8) : Θ ⊢[PRAAx] (remainingGuards one J L S H j u)[i.val]'i.isLt :=
    .hyp (List.mem_append_left _ (List.getElem_mem i.isLt))
  have hab : Θ ⊢[PRAAx] lt a b := real_lt_of_strip (stripDenominator one J H) a b (G 1)
  intro φ hφ
  simp only [paidGuards, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .orI₁ (.orI₁ (le_refl two))
  · exact .orI₂ (G 2)
  · exact .orI₁ (.orI₂ (.orI₂ (G 3)))
  · exact G 1
  · exact G 4
  · exact G 5
  · exact lt_scale_succ _ a b hab
  · exact .orI₁ (le_of_lt hab)
  · exact lt_four_five a b hab
  · exact G 6
  · exact .orI₂ (.orI₁ hab)
  · exact .orI₁ hab
  · exact G 7

/-! ### The floor from an excluded failure -/

/-- **The source floor from an excluded failure, at one node.** If the failed floor
`|P(z)| < 3/2^(μ+2)` together with the eight formulas of the remaining region derives `⊥`, then
the floor `|P(z)| ≥ 3/2^(μ+2)` holds under the thirteen paid guards. -/
theorem floor_of_exclusion {Δ : List (Fm PTm n)} (J L S H j u : PTm n)
    (hL : Δ ⊢[PRAAx] le one L)
    (act : Δ ⊢[PRAAx] le ((num 512*L+num 33)*rawDen (chartPoint (vertexCenter J S H j) u))
      ((num 1024*L)*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u)))
    (excl : (failedFloorAt one J L S H j u :: (remainingGuards one J L S H j u ++ Δ))
      ⊢[PRAAx] Fm.bot) :
    (paidGuards one J L S H j u ++ Δ) ⊢[PRAAx] sourceFloorAt one J L S H j u :=
  (failed_or_floor one J L S H j u).orE
    (.botE _ (discharge Fm.bot (failedFloorAt one J L S H j u :: remainingGuards one J L S H j u) _
      ((guarded_of_context Fm.bot _ Δ excl).weaken
        (fun _ hφ => List.mem_cons_of_mem _ (List.mem_append_right _ hφ)))
      (fun _ hφ => (List.mem_cons.mp hφ).elim (· ▸ Prf.hyp0)
        (fun h => (remaining_of_paid J L S H j u hL act _ h).wk))))
    Prf.hyp0

/-- **The excluded failure from the source floor, at one node.** The converse of
`floor_of_exclusion`: no hypothesis on `L` or on the abscissa is needed. -/
theorem exclusion_of_floor {Δ : List (Fm PTm n)} (J L S H j u : PTm n)
    (floor : (paidGuards one J L S H j u ++ Δ) ⊢[PRAAx] sourceFloorAt one J L S H j u) :
    (failedFloorAt one J L S H j u :: (remainingGuards one J L S H j u ++ Δ))
      ⊢[PRAAx] Fm.bot :=
  floor_failed_absurd Fm.bot
    (discharge _ _ _ ((guarded_of_context _ (paidGuards one J L S H j u) Δ floor).weaken
      (List.subset_append_right _ _)) (paid_of_remaining J L S H j u)).wk Prf.hyp0

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHSourceFloorRegion
