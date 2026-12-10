import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSelectedFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TubeMarksNodes
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder

/-!
# The root guard of a chart from the separation of the root list in the plane

The counted margin (`CutTransferCounted.counted_table_lower`) reads the roots of the split in the
coordinate of a chart: `rootGuard R (length R) w B` says that every entry `ρ` of the list `R` of
selected chart roots has `|ρ| ≤ 14/15` and `|w − ρ| ≥ 1/B`. The cut transfer
(`CutTransferCut.LowerAwayFromRoots`) has the separation in the plane:
`TubeMarksNodes.factorsApart R₀ z a G`, i.e. `|z − r| ≥ a/G` for every entry `r` of the root list
`R₀ = PrincipalTaylorSplit.roots q J t`. This module derives the first from the second.

How the two lists are related (definitions of the tree, for a centre `c`):

* `packet q J t c = normalizedRoots R₀ N c`, `N = splitDegree q J t`: the list of length `N` whose
  entry `i` is `normalized (entry R₀ (N − 1 − i)) c = (8/15)·(entry R₀ (N − 1 − i) − c)`
  (`CountedDiskPrincipalNormalizedRoots.normalized_entry`): every root, in the chart coordinate,
  in reverse order;
* `selectedRoots q J t c = selected (packet q J t c)`: the sublist of the entries `ρ` with
  `|ρ| ≤ 14/15`, in order; its entry `i` is the entry `sel mask i …` of the packet
  (`CountedDiskNormalizedRootPartition.filtered_entry`, `FilteredEnumeration.sel_spec`);
* a successful split has `length R₀ = N` (`GaussianTaylorSplitCore.root_count`).

So every selected root is `normalized r c` for an entry `r` of `R₀`, and with
`w = normalized z c`: `w − normalized r c = (8/15)·(z − r)`.

## Results

* `sourceIndex R N c i`: the index in `R` of the entry that the selected root `i` normalizes.
* `selected_entry`: for a list `R` with `length R = N` and `i` below the number of selected roots:
  `sourceIndex R N c i < length R` and
  `entry (selected (normalizedRoots R N c)) i = normalized (entry R (sourceIndex R N c i)) c`.
* `guard_at`, `chart_guard`: for a list `R` of length `N`, `factorsApart R z a G`, `1 ≤ G`,
  `1 ≤ B` and `15·G ≤ 8·a·B` (`1/B ≤ (8/15)·(a/G)`):
  `rootGuard (selected (normalizedRoots R N c)) (length …) (normalized z c) B`. All terms arbitrary.
* `principal_chart_guard`: the same for the principal split with status one and `B = 2^g`:
  `rootGuard (selectedRoots q J t c) (length (selectedRoots q J t c)) (normalized z c) (unit g)`
  from `factorsApart (PrincipalTaylorSplit.roots q J t) z a G` and `15·G ≤ 8·a·2^g`.

Not proved here: nothing. No hypothesis on the centre `c`, on the position of `z`, or on canonical
forms is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferCoverGuard

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sel sel_spec)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open CountedDiskBlaschkeCount (rootRadii)
open CountedDiskNormalizedRootPartition (mask selected filtered_length filtered_entry selected_radii
  subst_selected)
open CountedDiskPrincipalNormalizedRoots (normalized normalizedRoots normalized_length
  normalized_entry normalized_canonical subst_normalized subst_normalizedRoots)
open CountedDiskPrincipalSelectedFactors (selectedRoots)
open CountedDiskPrincipalSplitChart (splitDegree)
open CountedDiskRationalBlaschkeProduct (rootGuard)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_numerator_norm)
open GaussianNameArithmetic (sum_difference_cancel_right)
open GaussianRationalHorner (canonical qmul)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower)
open GaussianRationalLowerOrder (lower_mono)
open GaussianRationalMetric (qsub bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTravelScaling (inverse)
open PrincipalTaylorSplit (source status roots)
open QuadraticTaylorSplit (horizon splitStage)
open TubeMarksNodes (factorsApart subst_factorsApart factor_at)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The entry of the root list behind a selected chart root -/

/-- The index in `R` of the entry whose chart coordinate is the selected root `i`. -/
def sourceIndex (R N c i : PTm n) : PTm n :=
  monus N (succ (sel mask i (length (normalizedRoots R N c)) (normalizedRoots R N c)))

/-- **A selected chart root is the chart coordinate of an entry of the root list.** -/
theorem selected_entry (R N c i : PTm n)
    (hN : Γ ⊢[PRAAx] length R ≐ N)
    (hi : Γ ⊢[PRAAx] lt i (length (selected (normalizedRoots R N c)))) :
    Γ ⊢[PRAAx] lt (sourceIndex R N c i) (length R) ⋏
      (entry (selected (normalizedRoots R N c)) i ≐
        normalized (entry R (sourceIndex R N c i)) c) := by
  let P := normalizedRoots R N c
  let s := sel mask i (length P) P
  have spec := sel_spec mask (lt_congr (.eqRefl _) (filtered_length mask P) hi)
  have hs : Γ ⊢[PRAAx] lt s N := lt_congr (.eqRefl _) (normalized_length R N c) spec.andE₁
  have hk : Γ ⊢[PRAAx] lt (monus N (succ s)) (length R) :=
    lt_congr (.eqRefl _) hN.eqSymm (Common.monus_succ_lt N s hs)
  exact .andI hk ((filtered_entry mask P i hi).eqTrans (normalized_entry R N c s hs))

/-! ### The guard at one selected root -/

/-- `|8/15| ≥ 8/15`. -/
private theorem inverse_lower :
    Γ ⊢[PRAAx] lower (inverse (num 15) (num 8)) (num 8) (num 15) := by
  have h15 : Γ ⊢[PRAAx] le one (num 15) := Common.one_le_succ (num 14)
  refine lower_from_representation (radiusPoint (num 8) (num 15)) (radiusNumerator (num 8)) (num 15)
    (num 8) (num 15) h15 h15 (radius_represents (num 8) (num 15) h15) ?_
  exact le_congr (.eqRefl _) (congrMul (.eqRefl _) (radius_numerator_norm (num 8)).eqSymm)
    (le_of_eq_add (d := zero) (by ipra_ring))

/-- **The guard at one selected root.** -/
theorem guard_at (R N c z a G B i : PTm n)
    (hN : Γ ⊢[PRAAx] length R ≐ N)
    (hG : Γ ⊢[PRAAx] le one G) (hB : Γ ⊢[PRAAx] le one B)
    (hsep : Γ ⊢[PRAAx] le (num 15*G) (num 8*a*B))
    (apart : Γ ⊢[PRAAx] factorsApart R z a G)
    (hi : Γ ⊢[PRAAx] lt i (length (selected (normalizedRoots R N c)))) :
    Γ ⊢[PRAAx] bounded (entry (selected (normalizedRoots R N c)) i) (num 14) (num 15) ⋏
      lower (qsub (normalized z c) (entry (selected (normalizedRoots R N c)) i)) one B := by
  let P := normalizedRoots R N c
  let k := sourceIndex R N c i
  let r := entry R k
  have h15 : Γ ⊢[PRAAx] le one (num 15) := Common.one_le_succ (num 14)
  have src := selected_entry R N c i hN hi
  have far : Γ ⊢[PRAAx] lower (qsub z r) a G := factor_at R z a G k apart src.andE₁
  have scaled : Γ ⊢[PRAAx] qsub (normalized z c) (normalized r c) ≐
      qmul (inverse (num 15) (num 8)) (qsub z r) :=
    (GaussianRationalRoundedPower.multiplication_difference (inverse (num 15) (num 8))
      (qsub z c) (qsub r c)).eqTrans
      (qmul_congr (.eqRefl _) (sum_difference_cancel_right z r (GaussianRationalMetric.qnegative c)))
  have low : Γ ⊢[PRAAx] lower (qmul (inverse (num 15) (num 8)) (qsub z r)) (num 8*a) (num 15*G) :=
    product_lower _ _ (num 8) (num 15) a G h15 hG inverse_lower far
  have low' : Γ ⊢[PRAAx] lower (qmul (inverse (num 15) (num 8)) (qsub z r)) one B :=
    lower_mono _ (num 8*a) (num 15*G) one B (Common.one_le_mul _ _ h15 hG) hB
      (le_congr (one_mul _).eqSymm (.eqRefl _) hsep) low
  have dist : Γ ⊢[PRAAx] qmul (inverse (num 15) (num 8)) (qsub z r) ≐
      qsub (normalized z c) (entry (selected P) i) := by
    have e : Γ ⊢[PRAAx] qsub (normalized z c) (entry (selected P) i) ≐
        qsub (normalized z c) (normalized r c) :=
      GaussianRationalSyntheticDivision.qsub_congr (.eqRefl _) src.andE₂
    exact (e.eqTrans scaled).eqSymm
  have radii : Γ ⊢[PRAAx] rootRadii (selected P) (length (selected P)) :=
    selected_radii P (normalized_canonical R N c)
  have inside : Γ ⊢[PRAAx] canonical (entry (selected P) i) ⋏
      bounded (entry (selected P) i) (num 14) (num 15) := by
    ipra_elim radii at i with [hi] using [rootRadii]
  exact .andI inside.andE₂ (lower_congr dist (.eqRefl _) (.eqRefl _) low')

/-! ### The guard of the chart -/

/-- **The root guard of a chart from the separation in the plane**, for an arbitrary list `R` of
length `N`: with `w = normalized z c`, every selected chart root `ρ` has `|ρ| ≤ 14/15` and
`|w − ρ| ≥ 1/B`, if `|z − r| ≥ a/G` for every entry `r` of `R` and `1/B ≤ (8/15)·(a/G)`. -/
theorem chart_guard (R N c z a G B : PTm n)
    (hN : Γ ⊢[PRAAx] length R ≐ N)
    (hG : Γ ⊢[PRAAx] le one G) (hB : Γ ⊢[PRAAx] le one B)
    (hsep : Γ ⊢[PRAAx] le (num 15*G) (num 8*a*B))
    (apart : Γ ⊢[PRAAx] factorsApart R z a G) :
    Γ ⊢[PRAAx] rootGuard (selected (normalizedRoots R N c))
      (length (selected (normalizedRoots R N c))) (normalized z c) B := by
  refine .allI (.impI ?_)
  let s (t : PTm n) : PTm (n+1) := Syn.shift t
  let Sel : PTm (n+1) := selected (normalizedRoots (s R) (s N) (s c))
  let Δ : List (Fm PTm (n+1)) :=
    lt (var 0) (Syn.shift (length (selected (normalizedRoots R N c)))) :: Γ.map Fm.shift
  have hN' : Δ ⊢[PRAAx] length (s R) ≐ s N := by
    simpa only [s, Fm.shift, Syn.shift, Fm.subst_eq, subst_length] using hN.shift.wk
  have hG' : Δ ⊢[PRAAx] le one (s G) := (Order.shift_one_le hG).wk
  have hB' : Δ ⊢[PRAAx] le one (s B) := (Order.shift_one_le hB).wk
  have hsep' : Δ ⊢[PRAAx] le (num 15*s G) (num 8*s a*s B) := by
    simpa only [s, Fm.shift, Syn.shift, subst_le, PTm.subst_mul, PTm.subst_num] using hsep.shift.wk
  have apart' : Δ ⊢[PRAAx] factorsApart (s R) (s z) (s a) (s G) := by
    simpa only [s, Fm.shift, Syn.shift, subst_factorsApart] using apart.shift.wk
  have hi : Δ ⊢[PRAAx] lt (var 0) (length Sel) := by
    simpa only [Δ, Sel, s, Syn.shift, subst_length, subst_selected, subst_normalizedRoots] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (length (selected (normalizedRoots R N c)))))
  have point := guard_at (s R) (s N) (s c) (s z) (s a) (s G) (s B) (var 0) hN' hG' hB' hsep'
    apart' hi
  simpa only [Δ, Sel, s, Syn.shift, subst_selected, subst_normalizedRoots, subst_normalized] using
    point

/-- **The root guard of the chart of the principal split from the separation of its root list.**
`w = normalized z c` is the chart coordinate of `z` in the chart centred at `c`; the separation
exponent `g` satisfies `15·G ≤ 8·a·2^g`. -/
theorem principal_chart_guard (q J t c z a G g : PTm n)
    (hs : Γ ⊢[PRAAx] status q J t ≐ one) (hG : Γ ⊢[PRAAx] le one G)
    (hsep : Γ ⊢[PRAAx] le (num 15*G) (num 8*a*unit g))
    (apart : Γ ⊢[PRAAx] factorsApart (roots q J t) z a G) :
    Γ ⊢[PRAAx] rootGuard (selectedRoots q J t c) (length (selectedRoots q J t c))
      (normalized z c) (unit g) := by
  let S := source q J (succ t)
  let B := horizon q J (succ t)
  let T := splitStage q J t
  have htag : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S B ≐ one :=
    (GaussianTaylorSplitCore.returned_status S B T).eqSymm.eqTrans hs
  exact chart_guard (roots q J t) (splitDegree q J t) c z a G (unit g)
    (GaussianTaylorSplitCore.root_count S B T htag) hG (unit_positive g) hsep apart

#print axioms selected_entry
#print axioms guard_at
#print axioms chart_guard
#print axioms principal_chart_guard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferCoverGuard
