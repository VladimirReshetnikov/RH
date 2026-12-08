import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Counting.CountedDiskBlaschkeCircularMean
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerCharactersPointwise
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructionRoots

/-!
# A bound for a circle mean from bounds at the sample points

`CountedDiskBlaschkeCircularMean.circularMean P S m` is the mean `(1/m)·Σ_{i<m} P(S_i)` of the
values of the coefficient table `P` at the first `m` entries of the list `S`.

* `sampleRows P S m A B` is the object formula `∀ i < m, |P(S_i)| ≤ A/B`.
* `circular_mean_bounded`: if `1 ≤ m`, `1 ≤ B` and `sampleRows P S m A B`, then
  `|circularMean P S m| ≤ A/B`.
* `circular_mean_bounded_of_rows`: the same with the bound at the sample points given as a
  derivation under the binder of the index.
* `circular_mean_bounded_at_index`: the same with the bound given at one term, the computed index
  `failingIndex P S m A B` (the least index below `m` at which the bound fails), under the
  hypothesis that this index is below `m`. The hypothesis is a derivation in the given context,
  with no binder.

The table `P`, the list `S` and the count `m` are arbitrary terms. No property of the sample
points is used.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerContourMeanBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CountedDiskBlaschkeCircularMean (circularMean evaluationBody evaluation_at)
open GaussianRationalDivisionByNatural (average_bound)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (zero_body_sum)
open GaussianReconstructionRoots (distance_zero_iff)
open PrimeWindowTowerCharactersPointwise (counterexample sum_distance_of_counterexample)
open GaussianRationalHorner (evaluate qzero subst_evaluate)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `|P(S_i)| ≤ A/B` for every index `i < m`. -/
def sampleRows (P S m A B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    bounded (evaluate (Syn.shift P) (entry (Syn.shift S) (var 0))) (Syn.shift A) (Syn.shift B))

ipra_subst sampleRows [Syn.subst_shift, Syn.shift_subst]

/-- The bound at one sample point. -/
theorem sample_row_at (P S m A B i : PTm n) (rows : Γ ⊢[PRAAx] sampleRows P S m A B)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] bounded (evaluate P (entry S i)) A B := by
  have rule : Γ ⊢[PRAAx] lt i m ⟶ bounded (evaluate P (entry S i)) A B := by
    simpa only [sampleRows,Fm.subst_imp,subst_lt,subst_bounded,subst_evaluate,subst_entry,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using rows.allE i
  exact .impE rule hi

/-- **The mean is bounded by a bound at the sample points.** -/
theorem circular_mean_bounded (P S m A B : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hB : Γ ⊢[PRAAx] le one B) (rows : Γ ⊢[PRAAx] sampleRows P S m A B) :
    Γ ⊢[PRAAx] bounded (circularMean P S m) A B := by
  have terms : Γ ⊢[PRAAx] summandsBounded evaluationBody m (pairT P S) A B := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    have current : Δ ⊢[PRAAx]
        bounded (evaluate (Syn.shift P) (entry (Syn.shift S) (var 0))) (Syn.shift A)
          (Syn.shift B) :=
      rows.allOpen.wk.impE Prf.hyp0
    have pairEq : Syn.shift (pairT P S) = pairT (Syn.shift P) (Syn.shift S) := by
      simp only [Syn.shift, subst_pairT]
    rw [pairEq]
    exact bound_congr (evaluation_at (Γ := Δ) (Syn.shift P) (Syn.shift S) (var 0)).eqSymm
      (.eqRefl _) (.eqRefl _) current
  exact average_bound _ A B m hm hB (uniform_sum_bound evaluationBody m (pairT P S) A B hB terms)

/-- **The mean is bounded by a bound derived under the binder of the index.** -/
theorem circular_mean_bounded_of_rows (P S m A B : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hB : Γ ⊢[PRAAx] le one B)
    (rows : lt (var 0) (Syn.shift m) :: Γ.map Fm.shift ⊢[PRAAx]
      bounded (evaluate (Syn.shift P) (entry (Syn.shift S) (var 0))) (Syn.shift A)
        (Syn.shift B)) :
    Γ ⊢[PRAAx] bounded (circularMean P S m) A B :=
  circular_mean_bounded P S m A B hm hB (.allI (.impI rows))

/-- The least index below `m` at which `|P(S_i)| ≤ A/B` fails, and `m` if there is none. -/
def failingIndex (P S m A B : PTm n) : PTm n :=
  counterexample evaluationBody (qzero : PTm 2) m (pairT P S) (pairT P S) A B

/-- **The mean is bounded by a bound at the computed index.** If `|P(S_i)| ≤ A/B` holds at the
index `i = failingIndex P S m A B` under the hypothesis `i < m`, then
`|circularMean P S m| ≤ A/B`. -/
theorem circular_mean_bounded_at_index (P S m A B : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hB : Γ ⊢[PRAAx] le one B)
    (row : (lt (failingIndex P S m A B) m::Γ) ⊢[PRAAx]
      bounded (evaluate P (entry S (failingIndex P S m A B))) A B) :
    Γ ⊢[PRAAx] bounded (circularMean P S m) A B := by
  let y := pairT P S
  let i := counterexample evaluationBody (qzero : PTm 2) m y y A B
  have terms : Γ ⊢[PRAAx] distanceBounded (sum evaluationBody m y) (sum (qzero : PTm 2) m y)
      (m*A) B := by
    refine sum_distance_of_counterexample evaluationBody (qzero : PTm 2) m y y A B hB ?_
    have z0 : inst2 (qzero : PTm 2) i y = qzero := by simp [inst2]
    rw [z0]
    exact distance_congr (evaluation_at P S i).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      ((distance_zero_iff _ _ _ hB.wk).iffMpr row)
  exact average_bound _ A B m hm hB
    ((distance_zero_iff _ _ _ hB).iffMp
      (distance_congr (.eqRefl _) (zero_body_sum m y) (.eqRefl _) (.eqRefl _) terms))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerContourMeanBound
