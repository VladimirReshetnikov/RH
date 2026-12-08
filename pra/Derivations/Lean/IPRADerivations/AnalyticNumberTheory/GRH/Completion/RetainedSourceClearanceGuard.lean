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
  refine .allI (.impI ?_)
  have h' : Γ.map Fm.shift ⊢[PRAAx] diskFloor (Syn.shift q) (Syn.shift b) (Syn.shift J) (Syn.shift t)
      (Syn.shift c) (Syn.shift w) (Syn.shift B) := by
    simpa only [Fm.shift, Syn.shift, subst_diskFloor] using h.shift
  exact (disk_floor_at (Syn.shift q) (Syn.shift b) (Syn.shift J) (Syn.shift t) (Syn.shift c) (Syn.shift w)
    (Syn.shift B) (entry (Syn.shift (selectedRoots q b J t c)) (var 0)) h').wk

private theorem shift_count (q : PTm n) : Syn.shift (count q) = count (Syn.shift q) := by
  simp only [Syn.shift, GeneratedExponentTables.subst_count]

private theorem shift_height (J : PTm n) : Syn.shift (J+num 8) = Syn.shift J+num 8 := by
  simp only [Syn.shift, PTm.subst_add, PTm.subst_num]

private theorem shift_rowBound (H S : PTm n) :
    Syn.shift (two*(H*S)) = two*(Syn.shift H*Syn.shift S) := by
  simp only [Syn.shift, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero, two, one]

private theorem shift_num_le (c : ℕ) (a : PTm n)
    (h : Γ ⊢[PRAAx] le (num c) a) : Γ.map Fm.shift ⊢[PRAAx] le (num c) (Syn.shift a) := by
  simpa only [Syn.shift, PTm.subst_num] using Order.shift_le h

private theorem shift_vertexCenter (J S H j : PTm n) :
    Syn.shift (vertexCenter J S H j) =
      vertexCenter (Syn.shift J) (Syn.shift S) (Syn.shift H) (Syn.shift j) := by
  simp only [Syn.shift, subst_vertexCenter]

private theorem shift_selectedRoots (q b J t c : PTm n) :
    Syn.shift (selectedRoots q b J t c) =
      selectedRoots (Syn.shift q) (Syn.shift b) (Syn.shift J) (Syn.shift t) (Syn.shift c) := by
  simp only [Syn.shift, subst_selectedRoots]

private theorem shift_length (R : PTm n) : Syn.shift (length R) = length (Syn.shift R) := by
  simp only [Syn.shift, subst_length]

/-- **Separation of the selected roots from the floor at the selected roots.** -/
theorem separated_of_root_floor (q b J t S H j w B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q)) (ht : Γ ⊢[PRAAx] le (num 550) t)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hfloor : Γ ⊢[PRAAx] rootFloor q b J t (vertexCenter J S H j) w B) :
    Γ ⊢[PRAAx] separated (selectedRoots q b J t (vertexCenter J S H j))
      (length (selectedRoots q b J t (vertexCenter J S H j))) w B := by
  refine .allI (.impI ?_)
  let Δ : List (Fm PTm (n+1)) :=
    lt (var 0) (Syn.shift (length (selectedRoots q b J t (vertexCenter J S H j)))) :: Γ.map Fm.shift
  have hk : Δ ⊢[PRAAx]
      lt (var 0) (Syn.shift (length (selectedRoots q b J t (vertexCenter J S H j)))) := Prf.hyp0
  have q' : Δ ⊢[PRAAx] le one (Syn.shift q) := (Order.shift_one_le hq).wk
  have b' : Δ ⊢[PRAAx] lt (Syn.shift b) (count (Syn.shift q)) := shift_count q ▸ (Order.shift_lt hb).wk
  have t' : Δ ⊢[PRAAx] le (num 550) (Syn.shift t) := (shift_num_le 550 t ht).wk
  have S' : Δ ⊢[PRAAx] le one (Syn.shift S) := (Order.shift_one_le hS).wk
  have H' : Δ ⊢[PRAAx] le (Syn.shift H) (Syn.shift J+num 8) := shift_height J ▸ (Order.shift_le hH).wk
  have j' : Δ ⊢[PRAAx] le (Syn.shift j) (two*(Syn.shift H*Syn.shift S)) :=
    shift_rowBound H S ▸ (Order.shift_le hj).wk
  have hroot : Δ ⊢[PRAAx]
      canonical (entry (Syn.shift (selectedRoots q b J t (vertexCenter J S H j))) (var 0)) ⋏
        bounded (entry (Syn.shift (selectedRoots q b J t (vertexCenter J S H j))) (var 0))
          (num 14) (num 15) :=
    (selected_root_radii (Γ := Γ) q b J t (vertexCenter J S H j)).allOpen.wk.impE hk
  have hfl : Δ ⊢[PRAAx] floorAt (Syn.shift q) (Syn.shift b) (Syn.shift J) (Syn.shift t)
      (Syn.shift (vertexCenter J S H j)) (Syn.shift w) (Syn.shift B)
      (entry (Syn.shift (selectedRoots q b J t (vertexCenter J S H j))) (var 0)) :=
    hfloor.allOpen.wk.impE hk
  show Δ ⊢[PRAAx] lower (qsub (Syn.shift w)
    (entry (Syn.shift (selectedRoots q b J t (vertexCenter J S H j))) (var 0))) one (Syn.shift B)
  rw [shift_length, shift_selectedRoots, shift_vertexCenter] at hk
  rw [shift_selectedRoots, shift_vertexCenter] at hroot hfl
  rw [shift_selectedRoots, shift_vertexCenter]
  exact clear_at (Syn.shift q) (Syn.shift b) (Syn.shift J) (Syn.shift t) (Syn.shift S) (Syn.shift H)
    (Syn.shift j) (Syn.shift w) (Syn.shift B) (var 0) q' b' t' S' H' j' hk hroot hfl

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
