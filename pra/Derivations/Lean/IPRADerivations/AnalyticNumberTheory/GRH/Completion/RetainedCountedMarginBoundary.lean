import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedCountedMarginReference
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalBoundaryGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalNonprincipalCenter
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelGridMesh

/-!
# The circle cap of a retained remainder from a cap on the scheduled Taylor table

`RetainedCountedMarginCap` consumes a bound for the Blaschke remainder `G` of the counted reference
on the unit circle of the chart. This module reduces that bound to a bound for the scheduled Taylor
table itself, the retained counterpart of `CountedDiskPrincipalBoundaryCap`.

Fix `q ≥ 1`, a retained ordinal `b < count q`, an anchor `J`, a split stage `t ≥ 550`, a grid
denominator `S ≥ 1`, a height `H ≤ J + 8` and a row `j ≤ 2HS`. Let `c` be the point of real part two
on the ordinate `j/S` (`vertexCenter J S H j`), let `T` be the scheduled Taylor table of the `b`-th
retained packet at stage `t + 1` (`splitSource q b J t`), and let `w` be a canonical Gaussian
rational with `|w|² = 1`.

* `reference_cap`: `|T(c + (15/8) w)| ≤ M` implies `|reference(w)| ≤ 1 + M` (for `|w| ≤ 1`); the
  returned split differs from `T` by at most `2^{-(t+1)} ≤ 1` on the disk of radius `anchor J + 1`.
* `remainder_boundary_cap`: the same hypothesis implies `|G(w)| ≤ 1 + M`, because the Blaschke
  factors have modulus one at `w`.
* `circle_cap_of_source`: the object statement `sourceCircleCap` (the bound `|T(c + (15/8) u)| ≤ M'`
  for every canonical `u` with `|u|² = 1`) and `1 + M' ≤ M` give `unitCircleCap G M`.

Not proved here: the bound on `T` is a hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCountedMarginBoundary

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskBlaschkeCount (remainder_boundary_bound)
open CountedDiskBlaschkeRemainderPolynomial (remainder_factorization)
open CountedDiskCauchyUnitCircle (unitCircleCap)
open CountedDiskPrincipalBoundaryGeometry (chart_query_in_source)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric norm_from_distance_same)
open GaussianRationalHorner (evaluate canonical horner_canonical)
open GaussianRationalMetric (bounded qnormSq)
open GaussianRationalPowerAlgebra (unit_bounded)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (status)
open RetainedCountedMarginReference (splitSource splitDegree reference packet chartLeading selectedRoots
  outwardRoots outside remainder reference_value selected_factorization selected_root_radii outside_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst splitSource [NonprincipalExponentTaylorSplit.subst_source, GeneratedExponentTables.subst_block,
  subst_entry]
ipra_subst splitDegree [GaussianTaylorSplitCore.subst_degree, subst_splitSource,
  QuadraticTaylorSplit.subst_horizon]
ipra_subst packet [CountedDiskPrincipalNormalizedRoots.subst_normalizedRoots,
  GaussianTaylorSplitCore.subst_returnedRoots, subst_splitSource, subst_splitDegree,
  QuadraticTaylorSplit.subst_horizon, QuadraticTaylorSplit.subst_splitStage]
ipra_subst chartLeading [GaussianTaylorSplitCore.subst_returnedLead, GaussianRationalReciprocal.subst_power,
  CountedDiskPrincipalNormalizedRoots.subst_circleRadius, subst_splitSource, subst_splitDegree,
  QuadraticTaylorSplit.subst_horizon, QuadraticTaylorSplit.subst_splitStage]
ipra_subst remainder [RetainedCountedMarginFactors.subst_remainder, subst_packet, subst_chartLeading]
ipra_subst vertexCenter [ChangedLevelGridMesh.subst_centeredVertex]

/-- The split accuracy costs at most one unit of a bound on the scheduled table. -/
theorem reference_cap (q b J t S H j w M : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : let A := entry (block q) b
      Γ ⊢[PRAAx] status (sndT A) q (fstT A) J t ≐ one)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one)
    (hM : Γ ⊢[PRAAx] bounded (evaluate (splitSource q b J t) (chartPoint (vertexCenter J S H j) w)) M one) :
    Γ ⊢[PRAAx] bounded (evaluate (reference q b J t (vertexCenter J S H j)) w) (one+M) one := by
  let c := vertexCenter J S H j
  let z := chartPoint c w
  have h := RetainedTaylorSplitValueError.scheduled_error q b J t z (Common.pos_of_one_le hq) hb hs
    (chart_query_in_source J S H j w hS hH hj hw)
  have e := distance_congr (.eqRefl (evaluate (splitSource q b J t) z)) (reference_value q b J t c w hs).eqSymm
    (.eqRefl _) (.eqRefl _) h
  exact norm_from_distance_same (le_refl one)
    (distance_radius_mono_den (le_refl one) (unit_positive _)
      (distance_symmetric _ _ _ _ (unit_positive _) e)) hM

/-- On the unit circle the remainder has the modulus of the reference. -/
theorem remainder_boundary_cap (q b J t S H j w M : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : let A := entry (block q) b
      Γ ⊢[PRAAx] status (sndT A) q (fstT A) J t ≐ one)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hc : Γ ⊢[PRAAx] canonical w)
    (hw : Γ ⊢[PRAAx] qnormSq w ≐ fraction one one)
    (hM : Γ ⊢[PRAAx] bounded (evaluate (splitSource q b J t) (chartPoint (vertexCenter J S H j) w)) M one) :
    Γ ⊢[PRAAx] bounded (evaluate (remainder q b J t (vertexCenter J S H j)) w) (one+M) one := by
  let c := vertexCenter J S H j
  let R := selectedRoots q b J t c
  let U := outwardRoots q b J t c
  let f := evaluate (reference q b J t c) w
  have hh := selected_root_radii (Γ := Γ) q b J t c
  have wb := unit_bounded w hw
  have hf := remainder_factorization (outside q b J t c) R (length U) (length R) f w (outside_length q b J t c)
    wb hh (selected_factorization q b J t c w hs)
  exact remainder_boundary_bound R (length R) w f _ (one+M) hc hw hh (horner_canonical _ _ _) hf
    (reference_cap q b J t S H j w M hq hb hs hS hH hj wb hM)

/-- The scheduled Taylor table of the `b`-th retained packet is bounded by `M` at every point
`c + (15/8) u` with `u` a canonical Gaussian rational of squared modulus one. -/
def sourceCircleCap (q b J t c M : PTm n) : Fm PTm n :=
  .all ((canonical (var 0) ⋏ qnormSq (var 0) ≐ fraction one one) ⟶
    bounded (evaluate (Syn.shift (splitSource q b J t)) (chartPoint (Syn.shift c) (var 0))) (Syn.shift M) one)

private theorem shift_count (q : PTm n) : Syn.shift (count q) = count (Syn.shift q) := by
  simp only [Syn.shift, GeneratedExponentTables.subst_count]

private theorem shift_height (J : PTm n) : Syn.shift (J+num 8) = Syn.shift J+num 8 := by
  simp only [Syn.shift, PTm.subst_add, PTm.subst_num]

private theorem shift_rowBound (H S : PTm n) :
    Syn.shift (two*(H*S)) = two*(Syn.shift H*Syn.shift S) := by
  simp only [Syn.shift, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero, two, one]

private theorem shift_one_add (M : PTm n) : Syn.shift (one+M) = one+Syn.shift M := by
  simp only [Syn.shift, PTm.subst_add, PTm.subst_succ, PTm.subst_zero, one]

private theorem shift_splitSource (q b J t : PTm n) :
    Syn.shift (splitSource q b J t) =
      splitSource (Syn.shift q) (Syn.shift b) (Syn.shift J) (Syn.shift t) := by
  simp only [Syn.shift, subst_splitSource]

private theorem shift_vertexCenter (J S H j : PTm n) :
    Syn.shift (vertexCenter J S H j) =
      vertexCenter (Syn.shift J) (Syn.shift S) (Syn.shift H) (Syn.shift j) := by
  simp only [Syn.shift, subst_vertexCenter]

private theorem shift_remainder (q b J t c : PTm n) :
    Syn.shift (remainder q b J t c) =
      remainder (Syn.shift q) (Syn.shift b) (Syn.shift J) (Syn.shift t) (Syn.shift c) := by
  simp only [Syn.shift, subst_remainder]

private theorem shift_num_le (c : ℕ) (a : PTm n)
    (h : Γ ⊢[PRAAx] le (num c) a) : Γ.map Fm.shift ⊢[PRAAx] le (num c) (Syn.shift a) := by
  simpa only [Syn.shift, PTm.subst_num] using Order.shift_le h

/-- **Circle cap of the remainder from a circle cap of the scheduled table.** -/
theorem circle_cap_of_source (q b J t S H j M M' : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q)) (ht : Γ ⊢[PRAAx] le (num 550) t)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hM : Γ ⊢[PRAAx] le (one+M') M)
    (hsrc : Γ ⊢[PRAAx] sourceCircleCap q b J t (vertexCenter J S H j) M') :
    Γ ⊢[PRAAx] unitCircleCap (remainder q b J t (vertexCenter J S H j)) M := by
  refine .allI (.impI ?_)
  let w : PTm (n+1) := var 0
  let U : Fm PTm (n+1) := canonical w ⋏ qnormSq w ≐ fraction one one
  let Δ := U :: Γ.map Fm.shift
  have hu : Δ ⊢[PRAAx] U := Prf.hyp0
  have q' : Δ ⊢[PRAAx] le one (Syn.shift q) := (Order.shift_one_le hq).wk
  have b' : Δ ⊢[PRAAx] lt (Syn.shift b) (count (Syn.shift q)) := shift_count q ▸ (Order.shift_lt hb).wk
  have t' : Δ ⊢[PRAAx] le (num 550) (Syn.shift t) := (shift_num_le 550 t ht).wk
  have S' : Δ ⊢[PRAAx] le one (Syn.shift S) := (Order.shift_one_le hS).wk
  have H' : Δ ⊢[PRAAx] le (Syn.shift H) (Syn.shift J+num 8) := shift_height J ▸ (Order.shift_le hH).wk
  have j' : Δ ⊢[PRAAx] le (Syn.shift j) (two*(Syn.shift H*Syn.shift S)) :=
    shift_rowBound H S ▸ (Order.shift_le hj).wk
  have M'' : Δ ⊢[PRAAx] le (one+Syn.shift M') (Syn.shift M) := shift_one_add M' ▸ (Order.shift_le hM).wk
  have hs' := RetainedHorizontalNonprincipalCenter.split_success (Syn.shift q) (Syn.shift b) (Syn.shift J)
    (Syn.shift t) q' b' t'
  have opened : Δ ⊢[PRAAx] bounded (evaluate (Syn.shift (splitSource q b J t))
      (chartPoint (Syn.shift (vertexCenter J S H j)) w)) (Syn.shift M') one :=
    hsrc.allOpen.wk.impE hu
  rw [shift_splitSource, shift_vertexCenter] at opened
  have cap := remainder_boundary_cap (Syn.shift q) (Syn.shift b) (Syn.shift J) (Syn.shift t) (Syn.shift S)
    (Syn.shift H) (Syn.shift j) w (Syn.shift M') q' b' hs' S' H' j' hu.andE₁ hu.andE₂ opened
  have final := bounded_radius_mono_one M'' cap
  show Δ ⊢[PRAAx] bounded (evaluate (Syn.shift (remainder q b J t (vertexCenter J S H j))) w) (Syn.shift M) one
  rw [shift_remainder, shift_vertexCenter]
  exact final

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCountedMarginBoundary
