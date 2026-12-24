import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.SurfaceDilationScaling
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.LabelLatticeEstimate

/-! # Bounding the Euler weight from index-growing surface lattice partitions

Bridges `SurfaceDilationScaling.scaledThresholdFamily` and
`LabelLatticeEstimate.labelLattices` into `LabelCountEstimate`'s
`productTable.weight_bound_of_counts` at `Z = dyadicCost H e + 3 * C`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open BinaryDamping (sorted indicator)
open GeneratedModels (theory)
open LatticeCount (scaledThresholdFamily)
open ModelCompleteness (PRAModel)
open NaturalHistogram (count)
open RationalFiniteSum (dyadicCost)
open WeightedSelection (weight denominator)

variable {M : PRAModel} {x : M.V} {u : PTm 2} {A : PTm 3} {r K C H e : PTm 1}

/-- Full Euler product weight bound directly from `labelLattices` (fixed sublattice
error coefficient across all indices `c`). -/
theorem productTable.weight_bound_of_lattices {g W : PTm 2} {F : PTm 3}
    {N J d L k : PTm 1} (cut : le N J ∈ theory M x) (hd : le d C ∈ theory M x)
    (degree : le one d ∈ theory M x) (size : le one L ∈ theory M x)
    (rank : le one r ∈ theory M x) (hH : le one H ∈ theory M x) (he : le one e ∈ theory M x) :
    let y := (var 0 : PTm 1)
    let Z := dyadicCost H e + num 3 * C
    let X := sieveCutoff r d L C Z
    productTable M x g W u A F N J r (C * X) K X k →
    (∀ t, lt t N ∈ theory M x →
      (Primes.prime (succ (succ (inst2 g t y))) ⋏
        le (succ (succ (inst2 g t y))) (pw two L)) ∈ theory M x) →
    (∀ t, lt t J ∈ theory M x → le (succ (succ (inst2 g t y))) X ∈ theory M x) →
    (∀ b, lt b X ∈ theory M x → le (count g J y b) d ∈ theory M x) →
    sorted M x u (C * X) →
    (∀ l, lt l (C * X) ∈ theory M x → le one (inst2 u l y) ∈ theory M x ∧
      lt l (C * inst2 u l y) ∈ theory M x) →
    labelLattices M x u A r K H e →
    le (pw (weight g W N y) r) (coefficient d r Z * L * pw (denominator g N y) r) ∈ theory M x := by
  intro y Z X h small fit cap order bounds raw
  exact productTable.weight_bound_of_counts cut hd degree size rank hH he h small fit cap order
    bounds (raw.counts he)

/-- Common scaled-surface lattice threshold family for all Euler label masks
sending `j` to `i` (`i, j < r`). Allows sublattice dilation error at `c * v`
to grow naturally as `B * surface (c * v) e` with unbounded sublattice index `c`. -/
def scaledLabelLattices (M : PRAModel) (x : M.V) (u : PTm 2) (A : PTm 3) (r K H e : PTm 1) : Prop :=
  ∀ i, lt i r ∈ theory M x → scaledThresholdFamily M x u K H e
    (fun a => ∃ j, lt j r ∈ theory M x ∧ a = indicator (labelColumn A j) i)

theorem scaledLabelLattices.counts (data : scaledLabelLattices M x u A r K H e)
    (he : le one e ∈ theory M x) : labelCountBound M x u A r K H e := by
  intro i j hi hj
  have hz : lt zero r ∈ theory M x := ipra_fact [hj] => lt_of_le_of_lt (zero_le j) hj
  exact ⟨(data i hi).power he ⟨j, hj, rfl⟩ ⟨zero, hz, rfl⟩,
    (data i hi).power he ⟨zero, hz, rfl⟩ ⟨j, hj, rfl⟩⟩

theorem ordinaryPrefix.of_scaled_lattices (h : sorted M x u K)
    (size : ∀ l, lt l K ∈ theory M x → le one (inst2 u l (var 0)) ∈ theory M x)
    (rank : ∀ l, lt l K ∈ theory M x → lt l (C * inst2 u l (var 0)) ∈ theory M x)
    (hH : le one H ∈ theory M x) (he : le one e ∈ theory M x)
    (data : scaledLabelLattices M x u A r K H e) :
    ordinaryPrefix M x u A r K (dyadicCost H e + num 3 * C) :=
  ordinaryPrefix.of_counts h size rank hH he (data.counts he)

/-- Full Euler product weight bound from `scaledLabelLattices` at
`Z = dyadicCost H e + 3 * C`. -/
theorem productTable.weight_bound_of_scaled_lattices {g W : PTm 2} {F : PTm 3}
    {N J d L k : PTm 1} (cut : le N J ∈ theory M x) (hd : le d C ∈ theory M x)
    (degree : le one d ∈ theory M x) (size : le one L ∈ theory M x)
    (rank : le one r ∈ theory M x) (hH : le one H ∈ theory M x) (he : le one e ∈ theory M x) :
    let y := (var 0 : PTm 1)
    let Z := dyadicCost H e + num 3 * C
    let X := sieveCutoff r d L C Z
    productTable M x g W u A F N J r (C * X) K X k →
    (∀ t, lt t N ∈ theory M x →
      (Primes.prime (succ (succ (inst2 g t y))) ⋏
        le (succ (succ (inst2 g t y))) (pw two L)) ∈ theory M x) →
    (∀ t, lt t J ∈ theory M x → le (succ (succ (inst2 g t y))) X ∈ theory M x) →
    (∀ b, lt b X ∈ theory M x → le (count g J y b) d ∈ theory M x) →
    sorted M x u (C * X) →
    (∀ l, lt l (C * X) ∈ theory M x → le one (inst2 u l y) ∈ theory M x ∧
      lt l (C * inst2 u l y) ∈ theory M x) →
    scaledLabelLattices M x u A r K H e →
    le (pw (weight g W N y) r) (coefficient d r Z * L * pw (denominator g N y) r) ∈ theory M x := by
  intro y Z X h small fit cap order bounds raw
  exact productTable.weight_bound_of_counts cut hd degree size rank hH he h small fit cap order
    bounds (raw.counts he)

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
