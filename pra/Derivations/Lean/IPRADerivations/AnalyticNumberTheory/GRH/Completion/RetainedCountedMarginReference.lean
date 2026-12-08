import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedCountedMarginFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightStripSplitMargin

/-!
# The counted reference polynomial of a retained character at a grid vertex

Fix a modulus `q`, a retained ordinal `b < count q`, the report anchor `J` and a split stage `t`.
The existing splitter `NonprincipalExponentTaylorSplit` factors the scheduled Taylor table of the
`b`-th retained nonprincipal packet at stage `t + 1` into a leading coefficient and a root list;
`RetainedTaylorRightEdgeSplitMargin.buffer q b J t` is the product polynomial it returns.

This module transports that returned polynomial to the normalized counted disk used for the
principal character: the chart `w ↦ c + (15/8) w` centred at the point `c` of real part two on
the ordinate of the vertex (`CountedDiskPrincipalTaylorChart.vertexCenter`). It defines

* `reference q b J t c`, the coefficient table of `w ↦ buffer(c + (15/8) w)`;
* `packet q b J t c`, the returned roots in chart coordinates, and `chartLeading q b J t`;
* `selectedRoots`, `outwardRoots`, `outside`, `remainder`: the roots of the packet of radius at
  most `14/15`, the others, the polynomial of the others, and the Blaschke remainder;

and proves, whenever the splitter reports success (`status = 1`):

* `reference_product`: `reference(z) = chartLeading · ∏_{ρ ∈ packet} (z − ρ)`;
* `selected_factorization`: `reference(z) = outside(z) · ∏_{ρ ∈ selectedRoots} (z − ρ)`;
* `vertex_reference`, `center_reference`: at the vertex query the reference is the returned
  polynomial at the centred vertex, and at the origin it is the returned polynomial at the centre;
* `reference_center_lower`: `|reference(0)| ≥ 1/8` (from the existing right-strip margin of the
  returned split on the column of real part two), for stages `t ≥ 550`;
* `vertex_gap`: the stored value of the packet at the vertex, at stage `t + 1`, is within
  `2^{-(t+1)}` of the reference at the vertex query (from the existing split value error).

These are the retained counterparts of `CountedDiskPrincipalSplitChart.reference_product`,
`CountedDiskPrincipalSelectedFactors.selected_factorization`,
`CountedDiskPrincipalSplitCenter.reference_center_lower` and
`CountedDiskPrincipalSplitChart.vertex_gap`.

Not proved here: success of the splitter is a hypothesis `hs` of every theorem (it is discharged
in `RetainedCountedMarginStored` from `RetainedHorizontalNonprincipalCenter.split_success`), and
the disk bound `hz` on the centred vertex in `vertex_gap` is a hypothesis (discharged there from
`RetainedTaylorRightEdgeSplitMargin.vertex_radius`).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCountedMarginReference

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskBlaschkeCount (rootRadii)
open CountedDiskBlaschkeFactorization (linearProduct)
open CountedDiskNormalizedRootPartition (selected outward)
open CountedDiskPrincipalNormalizedRoots (normalizedRoots normalized_product normalized_length normalized_canonical)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery vertex_query_readback vertex_query_center)
open CountedDiskRetainedTaylorChart (circleRadius chartPoint)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qmul qzero)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation)
open GaussianRationalReciprocal (power)
open GaussianRationalSyntheticDivision (canonicalCoefficients qmul_congr)
open GaussianRationalTranslation (translated translated_length translation_evaluation evaluate_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianTaylorSplitCore (returnedRoots returnedLead returned_monic_length returned_product_evaluation
  returned_roots_canonical root_count returned_status)
open GeneratedExponentTables (block count)
open GeneratedVertexNormSamples (values values_succ)
open NonprincipalExponentTaylorSplit (source status)
open QuadraticRightBoxGrid (centeredVertex)
open QuadraticTaylorSplit (horizon splitStage)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedTaylorRightEdgeSplitMargin (buffer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The scheduled Taylor table of the `b`-th retained packet at stage `t + 1`. -/
def splitSource (q b J t : PTm n) : PTm n :=
  let A := entry (block q) b
  source (sndT A) q (fstT A) J (succ t)

/-- The degree found by the splitter. -/
def splitDegree (q b J t : PTm n) : PTm n :=
  GaussianTaylorSplitCore.degree (splitSource q b J t) (horizon q J (succ t))

/-- The returned split polynomial on the chart `w ↦ c + (15/8) w`. -/
def reference (q b J t c : PTm n) : PTm n :=
  let d := splitDegree q b J t
  dilated (translated (buffer q b J t) d c) d circleRadius

/-- The returned roots in chart coordinates, `ρ ↦ (8/15)(ρ − c)`. -/
def packet (q b J t c : PTm n) : PTm n :=
  normalizedRoots (returnedRoots (splitSource q b J t) (horizon q J (succ t)) (splitStage q J t))
    (splitDegree q b J t) c

/-- The leading coefficient on the chart. -/
def chartLeading (q b J t : PTm n) : PTm n :=
  qmul (returnedLead (splitSource q b J t) (horizon q J (succ t)) (splitStage q J t))
    (power circleRadius (splitDegree q b J t))

/-- The roots of the packet in the disk of radius `14/15`. -/
def selectedRoots (q b J t c : PTm n) : PTm n := selected (packet q b J t c)

/-- The remaining roots of the packet. -/
def outwardRoots (q b J t c : PTm n) : PTm n := outward (packet q b J t c)

/-- The polynomial `chartLeading · ∏ (z − ρ)` over the outward roots. -/
def outside (q b J t c : PTm n) : PTm n :=
  RetainedCountedMarginFactors.outsidePolynomial (packet q b J t c) (chartLeading q b J t)

/-- The Blaschke remainder of `outside` against the selected roots. -/
def remainder (q b J t c : PTm n) : PTm n :=
  RetainedCountedMarginFactors.remainder (packet q b J t c) (chartLeading q b J t)

/-- Success of the splitter, in the form used by the generic split core. -/
theorem core_status (q b J t : PTm n)
    (hs : let A := entry (block q) b
      Γ ⊢[PRAAx] status (sndT A) q (fstT A) J t ≐ one) :
    Γ ⊢[PRAAx] GaussianTaylorSplitCore.status (splitSource q b J t) (horizon q J (succ t)) ≐ one :=
  (returned_status (splitSource q b J t) (horizon q J (succ t)) (splitStage q J t)).eqSymm.eqTrans hs

theorem reference_value (q b J t c w : PTm n)
    (hs : let A := entry (block q) b
      Γ ⊢[PRAAx] status (sndT A) q (fstT A) J t ≐ one) :
    Γ ⊢[PRAAx] evaluate (reference q b J t c) w ≐ evaluate (buffer q b J t) (chartPoint c w) := by
  let C := buffer q b J t
  let d := splitDegree q b J t
  have hLen : Γ ⊢[PRAAx] length C ≐ succ d :=
    (GaussianRationalCoefficientScaling.scaled_length _ _).eqTrans
      (returned_monic_length _ _ _ (core_status q b J t hs))
  exact (dilation_evaluation (translated C d c) d circleRadius w (translated_length C d c)).eqTrans
    (translation_evaluation C d c (qmul circleRadius w) hLen)

theorem packet_canonical (q b J t c : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (packet q b J t c) :=
  normalized_canonical _ _ _

/-- **The reference is its leading coefficient times the product over the root packet.** -/
theorem reference_product (q b J t c z : PTm n)
    (hs : let A := entry (block q) b
      Γ ⊢[PRAAx] status (sndT A) q (fstT A) J t ≐ one) :
    Γ ⊢[PRAAx] evaluate (reference q b J t c) z ≐
      qmul (chartLeading q b J t) (linearProduct (packet q b J t c) (length (packet q b J t c)) z) := by
  let S := splitSource q b J t
  let B := horizon q J (succ t)
  let T := splitStage q J t
  let R := returnedRoots S B T
  let d := splitDegree q b J t
  have htag := core_status q b J t hs
  have h := normalized_product R d c z (returned_roots_canonical S B T htag) (root_count S B T htag)
  have e : Γ ⊢[PRAAx] linearProduct (packet q b J t c) d z ≐
      linearProduct (packet q b J t c) (length (packet q b J t c)) z := by
    ipra_congr (linearProduct (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (packet q b J t c), (normalized_length R d c).eqSymm, .eqRefl z]
      using [packet, CountedDiskBlaschkeFactorization.subst_linearProduct]
  exact (reference_value q b J t c z hs).eqTrans
    ((returned_product_evaluation S B T (chartPoint c z) htag).eqTrans
      ((qmul_congr (.eqRefl _) h).eqTrans
        ((qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr (.eqRefl _) e))))

/-- **Factorization of the reference into selected roots times the outward polynomial.** -/
theorem selected_factorization (q b J t c z : PTm n)
    (hs : let A := entry (block q) b
      Γ ⊢[PRAAx] status (sndT A) q (fstT A) J t ≐ one) :
    Γ ⊢[PRAAx] evaluate (reference q b J t c) z ≐
      qmul (evaluate (outside q b J t c) z)
        (linearProduct (selectedRoots q b J t c) (length (selectedRoots q b J t c)) z) :=
  RetainedCountedMarginFactors.selected_factorization _ _ _ z (reference_product q b J t c z hs)

theorem selected_root_radii (q b J t c : PTm n) :
    Γ ⊢[PRAAx] rootRadii (selectedRoots q b J t c) (length (selectedRoots q b J t c)) :=
  RetainedCountedMarginFactors.selected_root_radii _ (packet_canonical q b J t c)

theorem outside_length (q b J t c : PTm n) :
    Γ ⊢[PRAAx] length (outside q b J t c) ≐ succ (length (outwardRoots q b J t c)) :=
  RetainedCountedMarginFactors.outside_length _ _

/-- At the vertex query the reference is the returned polynomial at the centred vertex. -/
theorem vertex_reference (q b J t S H i j : PTm n)
    (hs : let A := entry (block q) b
      Γ ⊢[PRAAx] status (sndT A) q (fstT A) J t ≐ one)
    (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] evaluate (reference q b J t (vertexCenter J S H j)) (vertexQuery S i) ≐
      evaluate (buffer q b J t) (centeredVertex J S H i j) :=
  (reference_value q b J t (vertexCenter J S H j) (vertexQuery S i) hs).eqTrans
    (evaluate_congr (.eqRefl (buffer q b J t)) (vertex_query_readback J S H i j hS))

/-- At the origin of the chart the reference is the returned polynomial at the centre. -/
theorem center_reference (q b J t S H j : PTm n)
    (hs : let A := entry (block q) b
      Γ ⊢[PRAAx] status (sndT A) q (fstT A) J t ≐ one)
    (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] evaluate (reference q b J t (vertexCenter J S H j)) qzero ≐
      evaluate (buffer q b J t) (centeredVertex J S H (two*S) j) :=
  (evaluate_congr (.eqRefl (reference q b J t (vertexCenter J S H j))) (vertex_query_center S hS)).eqSymm.eqTrans
    (vertex_reference q b J t S H (two*S) j hs hS)

/-- **Centre margin.** The reference has modulus at least `1/8` at the origin of its chart. -/
theorem reference_center_lower (q b J t S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (ht : Γ ⊢[PRAAx] le (num 550) t)
    (hs : let A := entry (block q) b
      Γ ⊢[PRAAx] status (sndT A) q (fstT A) J t ≐ one) :
    Γ ⊢[PRAAx] lower (evaluate (reference q b J t (vertexCenter J S H j)) qzero) one (num 8) :=
  lower_congr (center_reference q b J t S H j hs hS).eqSymm (.eqRefl _) (.eqRefl _)
    (RetainedTaylorRightStripSplitMargin.split_lower q b J t S H (two*S) j hq hb hS (le_refl _)
      (le_of_eq_add (d := two*S) (by ipra_ring)) hj hJ ht hs)

/-- **Evaluator gap.** The stored Taylor value of the packet at the vertex is within
`2^{-(t+1)}` of the reference at the vertex query. -/
theorem vertex_gap (q b J t S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : let A := entry (block q) b
      Γ ⊢[PRAAx] status (sndT A) q (fstT A) J t ≐ one)
    (hS : Γ ⊢[PRAAx] le one S)
    (hz : Γ ⊢[PRAAx] bounded (centeredVertex J S H i j) (succ (anchor J)) one) :
    Γ ⊢[PRAAx] distanceBounded
      (entry (values q J (succ t) (centeredVertex J S H i j)) (succ b))
      (evaluate (reference q b J t (vertexCenter J S H j)) (vertexQuery S i)) one (unit (succ t)) :=
  distance_congr (values_succ q J (succ t) (centeredVertex J S H i j) b hb).eqSymm
    (vertex_reference q b J t S H i j hs hS).eqSymm (.eqRefl _) (.eqRefl _)
    (RetainedTaylorSplitValueError.scheduled_error q b J t (centeredVertex J S H i j)
      (Common.pos_of_one_le hq) hb hs hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCountedMarginReference
