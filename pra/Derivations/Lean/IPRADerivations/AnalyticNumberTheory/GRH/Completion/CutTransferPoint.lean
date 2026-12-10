import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginStepApart

/-!
# A root of one table against a lower bound of a nearby table

Two tables `P` (the table of the pinned stage) and `P'` (the table of the free, higher stage) and a
point `r`:

* `|P(r)| ≤ 1/U` (`r` is a root of the split of `P`, so it is an approximate zero of `P`),
* `|P'(r) − P(r)| ≤ e/F` (closeness of the two tables at `r`),
* `|P'(r)| ≥ m/D` (a lower bound of the other table at `r`).

The first two give `|P'(r)| ≤ e/F + 1/U`, which contradicts the third when
`e/F + 1/U < m/D`, in cleared form `(e·U + F)·D < m·U·F`.

## Results

* `small_of_close`: `|P'(r)| ≤ (e·U + F)/(U·F)` from the residual of `P` at `r` and closeness.
* `transfer_at_root`: every formula from the residual, closeness, the lower bound and the size
  inequality `(e·U + F)·D < m·U·F`. All terms are arbitrary; no table is specified.
* `principal_root_residual`: for the principal split of stage `k` (`PrincipalTaylorSplit`), a listed
  root `R_i` with `|R_i| ≤ anchor J` has `|source q J (k+1) (R_i)| ≤ 1/2^(2(k+1))`
  (from `PrincipalTaylorSplitValueError.scheduled_inner_error`; the root is an exact zero of the
  returned product). `MarginStepApart.budgeted_root_residual` with
  `PrincipalTaylorSplitValueError.split_budget` gives `1/2^(k+1)` on the larger disk
  `|R_i| ≤ anchor J + 1`.
* `principal_transfer_at_root`: `transfer_at_root` for a listed root of the principal split of stage
  `k` and the table of an arbitrary stage `k'`, with `U = 2^(2(k+1))`.

Not proved here (explicit hypotheses): closeness of the two tables at the root, the lower bound of
the table of the other stage at the root, the success tag of the split of stage `k`, the position
`|R_i| ≤ anchor J`, and the size inequality. The stage `k'` is an arbitrary term; no hypothesis
relates it to `k`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferPoint

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono norm_from_distance_same)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianTaylorSplitCore (returned_product_evaluation root_count returned_status)
open QuadraticTaylorSplit (horizon splitStage)
open QuarticTaylorCoefficientProgram (anchor)
open ContourCountContradiction (lower_bounded_absurd)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### One point, two tables -/

/-- **The other table is small at an approximate zero.** `|P'(r)| ≤ e/F + 1/U`, as
`(e·U + F)/(U·F)`, from `|P(r)| ≤ 1/U` and `|P'(r) − P(r)| ≤ e/F`. -/
theorem small_of_close (P P' r e F U : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hU : Γ ⊢[PRAAx] le one U)
    (close : Γ ⊢[PRAAx] distanceBounded (evaluate P' r) (evaluate P r) e F)
    (resid : Γ ⊢[PRAAx] bounded (evaluate P r) one U) :
    Γ ⊢[PRAAx] bounded (evaluate P' r) (e*U+F) (U*F) := by
  have hUF : Γ ⊢[PRAAx] le one (U*F) := Common.one_le_mul _ _ hU hF
  exact norm_from_distance_same hUF
    (distance_radius_mono _ _ e F (e*U) (U*F) hF hUF (by ipra_le!) close)
    (bounded_radius_mono _ one U F (U*F) hU hUF (by ipra_le!) resid)

/-- **Transfer at a root.** A point `r` with `|P(r)| ≤ 1/U`, `|P'(r) − P(r)| ≤ e/F` and
`|P'(r)| ≥ m/D` derives every formula if `(e·U + F)·D < m·U·F`. -/
theorem transfer_at_root (P P' r e F U m D : PTm n) (φ : Fm PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hU : Γ ⊢[PRAAx] le one U) (hD : Γ ⊢[PRAAx] le one D)
    (close : Γ ⊢[PRAAx] distanceBounded (evaluate P' r) (evaluate P r) e F)
    (resid : Γ ⊢[PRAAx] bounded (evaluate P r) one U)
    (low : Γ ⊢[PRAAx] lower (evaluate P' r) m D)
    (size : Γ ⊢[PRAAx] lt ((e*U+F)*D) (m*(U*F))) : Γ ⊢[PRAAx] φ :=
  lower_bounded_absurd (evaluate P' r) m D (e*U+F) (U*F) φ hD (Common.one_le_mul _ _ hU hF) low
    (small_of_close P P' r e F U hF hU close resid) size

/-! ### The principal split -/

/-- **The residual at a listed root of the principal split**, on the disk of the anchor:
`|source q J (k+1) (R_i)| ≤ 1/2^(2(k+1))` if `|R_i| ≤ anchor J`. -/
theorem principal_root_residual (q J k i : PTm n)
    (hs : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q J k ≐ one)
    (hi : Γ ⊢[PRAAx] lt i (length (PrincipalTaylorSplit.roots q J k)))
    (hz : Γ ⊢[PRAAx] bounded (entry (PrincipalTaylorSplit.roots q J k) i) (anchor J) one) :
    Γ ⊢[PRAAx] bounded (evaluate (PrincipalTaylorSplit.source q J (succ k))
      (entry (PrincipalTaylorSplit.roots q J k) i)) one (unit (two*succ k)) := by
  let S := PrincipalTaylorSplit.source q J (succ k)
  let B := horizon q J (succ k)
  let t := splitStage q J k
  let R := PrincipalTaylorSplit.roots q J k
  let z := entry R i
  have tag : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S B ≐ one :=
    (returned_status S B t).eqSymm.eqTrans hs
  exact (GaussianReconstructionRoots.distance_zero_iff _ _ _ (unit_positive (two*succ k))).iffMp
    (distance_congr (.eqRefl _)
      ((returned_product_evaluation S B t z tag).eqTrans ((qmul_congr (.eqRefl _)
        (GaussianReconstructionRoots.product_listed_zero R _ i
          (lt_congr (.eqRefl _) (root_count S B t tag) hi))).eqTrans (qmul_zero_right _)))
      (.eqRefl _) (.eqRefl _)
      (PrincipalTaylorSplitValueError.scheduled_inner_error q J k z hs hz))

/-- **Transfer at a root of the principal split.** A listed root `R_i` of the split of stage `k`
with `|R_i| ≤ anchor J`, at which the table of the stage `k'` is within `e/F` of the table of the
stage `k` and is at least `m/D`, derives every formula if
`(e·2^(2(k+1)) + F)·D < m·2^(2(k+1))·F`. -/
theorem principal_transfer_at_root (q J k k' i e F m D : PTm n) (φ : Fm PTm n)
    (hs : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q J k ≐ one)
    (hi : Γ ⊢[PRAAx] lt i (length (PrincipalTaylorSplit.roots q J k)))
    (hz : Γ ⊢[PRAAx] bounded (entry (PrincipalTaylorSplit.roots q J k) i) (anchor J) one)
    (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (close : Γ ⊢[PRAAx] distanceBounded
      (evaluate (PrincipalTaylorSplit.source q J (succ k')) (entry (PrincipalTaylorSplit.roots q J k) i))
      (evaluate (PrincipalTaylorSplit.source q J (succ k)) (entry (PrincipalTaylorSplit.roots q J k) i))
      e F)
    (low : Γ ⊢[PRAAx] lower
      (evaluate (PrincipalTaylorSplit.source q J (succ k')) (entry (PrincipalTaylorSplit.roots q J k) i))
      m D)
    (size : Γ ⊢[PRAAx] lt ((e*unit (two*succ k)+F)*D) (m*(unit (two*succ k)*F))) :
    Γ ⊢[PRAAx] φ :=
  transfer_at_root (PrincipalTaylorSplit.source q J (succ k))
    (PrincipalTaylorSplit.source q J (succ k')) (entry (PrincipalTaylorSplit.roots q J k) i)
    e F (unit (two*succ k)) m D φ hF (unit_positive _) hD close
    (principal_root_residual q J k i hs hi hz) low size

#print axioms small_of_close
#print axioms transfer_at_root
#print axioms principal_root_residual
#print axioms principal_transfer_at_root

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferPoint
