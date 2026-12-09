import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedSourceClearancePoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedCountedMarginGoal

/-!
# Separation of the selected roots of a retained reference from a floor on the stored table

Fix a modulus `q ≥ 1`, a retained ordinal `b < count q`, an anchor `J`, a split stage `t ≥ 550`, a
grid denominator `S ≥ 1`, a height `H ≤ J + 8` and a row `j ≤ 2HS`. Let `c` be the point of real
part two on the ordinate `j/S`, `T(z) = entry (values q J (t+1) z) (b+1)` the stored value of the
scheduled Taylor table of the `b`-th retained packet, `P` the counted reference of that packet on
the chart `u ↦ c + (15/8) u` and `R` the list of the roots of `P` of chart radius at most `14/15`.
Let `w` and `B` be arbitrary terms (a chart coordinate and a separation denominator).

Two object formulas state a floor on `T`:

* `diskFloor q b J t c w B`: for every `u`,

    `(u canonical and |w − u| ≤ 1/B)  ⟶  |T(c + (15/8) u)| ≥ 2 · 2^{-(t+1)}`;

* `rootFloor q b J t c w B`: the same implication for `u = R_m`, for every `m < length R`.

Proved:

* `disk_floor_at`: `diskFloor` gives the implication at every term `u`;
* `root_floor_of_disk_floor`: `diskFloor` implies `rootFloor`;
* `separated_of_root_floor`: `rootFloor` implies
  `RetainedCountedMarginGoal.separated R (length R) w B`, that is `|w − R_m| ≥ 1/B` for every
  `m < length R`;
* `separated_of_disk_floor`: the composition.

This is the retained counterpart of `CountedDiskPrincipalSourceClearance.selected_entry_clear`,
with the quantifier over the root index closed.

Not proved here: the floor is a hypothesis of the last three statements.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSourceClearanceGuard

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianRationalHorner (canonical)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (values)
open RetainedCountedMarginBoundary (subst_vertexCenter subst_packet)
open RetainedCountedMarginGoal (separated)
open RetainedCountedMarginReference (selectedRoots selected_root_radii)
open RetainedSourceClearancePoint (floorAt clear_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst chartPoint [CountedDiskPrincipalNormalizedRoots.subst_circleRadius]
ipra_subst selectedRoots [subst_packet, CountedDiskNormalizedRootPartition.subst_selected]
ipra_subst floorAt [subst_chartPoint, GeneratedVertexNormSamples.subst_values,
  GaussianCoefficientNameBounds.subst_unit, subst_entry, one, two]

/-- **Floor on the disk.** For every `u`: if `u` is a canonical Gaussian rational within `1/B` of
`w`, then the stored table of the `b`-th retained packet has modulus at least `2 · 2^{-(t+1)}` at
the chart point `c + (15/8) u`. -/
def diskFloor (q b J t c w B : PTm n) : Fm PTm n :=
  .all (floorAt (Syn.shift q) (Syn.shift b) (Syn.shift J) (Syn.shift t) (Syn.shift c) (Syn.shift w)
    (Syn.shift B) (var 0))

ipra_subst diskFloor [subst_floorAt, Syn.subst_shift, Syn.shift_subst]

/-- **Floor at the selected roots.** For every `m < length R`: if the selected root `R_m` is
within `1/B` of `w`, then the stored table of the `b`-th retained packet has modulus at least
`2 · 2^{-(t+1)}` at the chart point `c + (15/8) R_m`. -/
def rootFloor (q b J t c w B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (length (selectedRoots q b J t c))) ⟶
    floorAt (Syn.shift q) (Syn.shift b) (Syn.shift J) (Syn.shift t) (Syn.shift c) (Syn.shift w)
      (Syn.shift B) (entry (Syn.shift (selectedRoots q b J t c)) (var 0)))

/-- The floor on the disk, at one term. -/
theorem disk_floor_at (q b J t c w B u : PTm n) (h : Γ ⊢[PRAAx] diskFloor q b J t c w B) :
    Γ ⊢[PRAAx] floorAt q b J t c w B u := by
  simpa only [subst_floorAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using Prf.allE u h

/-- **The floor on the disk gives the floor at the selected roots.** -/
theorem root_floor_of_disk_floor (q b J t c w B : PTm n)
    (h : Γ ⊢[PRAAx] diskFloor q b J t c w B) : Γ ⊢[PRAAx] rootFloor q b J t c w B := by
  unfold rootFloor
  ipra_enter [_hm] with [h] using [subst_diskFloor, subst_selectedRoots, subst_length]
  exact disk_floor_at _ _ _ _ _ _ _ _ h

/-- **Separation of the selected roots from the floor at the selected roots.** -/
theorem separated_of_root_floor (q b J t S H j w B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q)) (ht : Γ ⊢[PRAAx] le (num 550) t)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hfloor : Γ ⊢[PRAAx] rootFloor q b J t (vertexCenter J S H j) w B) :
    Γ ⊢[PRAAx] separated (selectedRoots q b J t (vertexCenter J S H j))
      (length (selectedRoots q b J t (vertexCenter J S H j))) w B := by
  unfold separated
  ipra_enter [hk] with [hq, hb, ht, hS, hH, hj]
    using [GeneratedExponentTables.subst_count, subst_vertexCenter, subst_selectedRoots, subst_length,
      subst_lt, subst_le, PTm.subst_add, PTm.subst_mul, PTm.subst_num, PTm.subst_succ, PTm.subst_zero, one, two]
  have hroot := (selected_root_radii (Γ := Γ) q b J t (vertexCenter J S H j)).allOpen.wk.impE Prf.hyp0
  have hfl := hfloor.allOpen.wk.impE Prf.hyp0
  simp only [Syn.shift, subst_length, subst_selectedRoots, subst_vertexCenter] at hroot hfl
  exact clear_at _ _ _ _ _ _ _ _ _ (var 0) hq hb ht hS hH hj hk hroot hfl

/-- **Separation of the selected roots from the floor on the disk.** -/
theorem separated_of_disk_floor (q b J t S H j w B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q)) (ht : Γ ⊢[PRAAx] le (num 550) t)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hfloor : Γ ⊢[PRAAx] diskFloor q b J t (vertexCenter J S H j) w B) :
    Γ ⊢[PRAAx] separated (selectedRoots q b J t (vertexCenter J S H j))
      (length (selectedRoots q b J t (vertexCenter J S H j))) w B :=
  separated_of_root_floor q b J t S H j w B hq hb ht hS hH hj
    (root_floor_of_disk_floor q b J t (vertexCenter J S H j) w B hfloor)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSourceClearanceGuard
