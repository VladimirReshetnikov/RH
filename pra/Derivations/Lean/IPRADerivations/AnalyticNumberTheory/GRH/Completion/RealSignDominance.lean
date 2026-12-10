import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalRootLogDerivative
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSingleSlotSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalRowBudgetSum
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianCoordinateRadius
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalScale
import IPRADerivations.Core.CongruenceTactic
import IPRADerivations.Core.SumOrder

/-!
# The term of one root dominates the root sum near that root

`R` is a list of Gaussian rationals, `N` a number of entries, `x` a point, `k < N` the index of a
distinguished root `a = R_k`. `GaussianRationalRootLogDerivative.rootSum R N x` is
`Σ_{i<N} 1/(x − R_i)`; `pole R x k` is the term `1/(x − R_k)`.

In the reference proof the continued function has at a real point `a` at most a simple pole, and the
sign of the residue is read off on real `x > a` near `a` (`Lib/Analytic/Landau.lean`, lines 186–199:
`(z − a)·Ψ(z) → c`, restricted to real `x > a`). For a root sum the same reading is: at `x = a + η`
the term `1/(x − a) = 1/η` exceeds the sum of all other terms as soon as the other roots are at
distance at least `D·η` from `x`. With `η = 1/E` this is the separation `|x − R_i| ≥ D/E`.

* `separated R N x k D E`: `|x − R_i| ≥ D/E` for every `i < N`, `i ≠ k`.
* `root_sum_near_pole`: under `separated`, `|Σ_{i<N} 1/(x − R_i) − 1/(x − R_k)| ≤ N·E/D`.
* `root_sum_real_part`: the real parts: `re (1/(x − R_k)) ≤ re Σ_{i<N} 1/(x − R_i) + N·E/D`.
* `root_sum_real_dominant`: if moreover `1/(x − R_k)` is the natural number `E` (the root `R_k` is
  real and `x = R_k + 1/E`), then `E ≤ re Σ_{i<N} 1/(x − R_i) + N·E/D`, that is,
  `re Σ_{i<N} 1/(x − R_i) ≥ (1 − N/D)/η` with `η = 1/E`.

Only the entry at the index `k` is counted with the dominant term. A second entry equal to `R_k`
violates `separated` (its distance to `x` is `η < D·η`), so the statements say nothing for a list
that repeats the root; a list of distinct rationals is the case covered.

Hypotheses: `1 ≤ D`, `1 ≤ E`, `k < N`, `separated`, and in `root_sum_real_dominant` the equation
`pole R x k ≐ naturalPoint E`. None of them is proved here.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSignDominance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (qsub subst_qsub bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal subst_reciprocal reciprocal_canonical)
open GaussianRationalLowerBounds (lower)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalRootLogDerivative (rootBody rootSum term_at)
open GaussianRationalSingleSlotSum (slotBody slot_at slot_hit slot_miss sum_slot)
open GaussianRationalRowBudgetSum (rowBounds total_error)
open GaussianRationalNaturalScale (naturalPoint)
open RationalValueBounds (upper upper_congr upper_of_radius radius_symmetric)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The term `1/(x − R_k)` of the root with index `k`. -/
abbrev pole (R x k : PTm n) : PTm n := reciprocal (qsub x (entry R k))

/-- Every root other than the one with index `k` is at distance at least `D/E` from `x`. -/
def separated (R N x k D E : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift k) ⟶
    lower (qsub (Syn.shift x) (entry (Syn.shift R) (var 0))) (Syn.shift D) (Syn.shift E))

ipra_subst separated [Syn.subst_shift, Syn.shift_subst]

/-- One term of the root sum against the single-slot program that holds `1/(x − R_k)` at the index
`k`: the distance is zero at `k` and at most `E/D` elsewhere. -/
theorem pole_row (R x k i D E : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (sep : Γ ⊢[PRAAx] neg (i ≐ k) ⟶ lower (qsub x (entry R i)) D E) :
    Γ ⊢[PRAAx] distanceBounded (inst2 rootBody i (pairT R x))
      (inst2 slotBody i (pairT k (pole R x k))) (one*E) D := by
  refine .orE (LeanProofs.IPRA.eq_or_ne i k) ?_ ?_
  · have e : (i ≐ k) :: Γ ⊢[PRAAx] reciprocal (qsub x (entry R i)) ≐ pole R x k := by
      ipra_congr (reciprocal (qsub (var 0) (entry (var 1) (var 2))) : PTm 3)
        with [.eqRefl x, .eqRefl R, Prf.hyp0]
    exact distance_congr ((term_at R x i).eqTrans e).eqSymm
      ((slot_at k i (pole R x k)).eqTrans (slot_hit i k (pole R x k) Prf.hyp0)).eqSymm
      (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hD.wk (zero_le (one*E))
        (GaussianRationalPowerDifference.distance_refl_zero (pole R x k) D hD.wk))
  · have far := GaussianRationalLowerBounds.inverse_bound (qsub x (entry R i)) D E hD.wk hE.wk
      (sep.wk.impE Prf.hyp0)
    exact distance_congr (term_at R x i).eqSymm
      ((slot_at k i (pole R x k)).eqTrans (slot_miss i k (pole R x k) Prf.hyp0)).eqSymm
      (one_mul E).eqSymm (.eqRefl _)
      ((GaussianReconstructionRoots.distance_zero_iff _ E D hD.wk).iffMpr far)

/-- The rows of the comparison of the root sum with the single-slot sum. -/
theorem pole_rows (R N x k D E : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (sep : Γ ⊢[PRAAx] separated R N x k D E) :
    Γ ⊢[PRAAx] rowBounds rootBody slotBody (one : PTm 2) N (pairT R x) (pairT k (pole R x k))
      zero E D := by
  refine .allI (.impI ?_)
  have h := pole_row (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) (Syn.shift R) (Syn.shift x)
    (Syn.shift k) (var 0) (Syn.shift D) (Syn.shift E) (Order.shift_one_le hD).wk
    (Order.shift_one_le hE).wk (Prf.impE sep.allOpen.wk Prf.hyp0)
  simpa only [pole, Syn.shift, subst_pairT, subst_reciprocal, subst_qsub, subst_entry, inst2, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using h

/-- **The root sum near one of its poles.** If every other root is at distance at least `D/E` from
`x`, then `|Σ_{i<N} 1/(x − R_i) − 1/(x − R_k)| ≤ N·E/D`. -/
theorem root_sum_near_pole (R N x k D E : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le one E) (hk : Γ ⊢[PRAAx] lt k N)
    (sep : Γ ⊢[PRAAx] separated R N x k D E) :
    Γ ⊢[PRAAx] distanceBounded (rootSum R N x) (pole R x k) (N*E) D :=
  distance_congr (.eqRefl _) (sum_slot k N (pole R x k) (reciprocal_canonical _) hk)
    (congrMul (sum_one_body N zero) (.eqRefl E)) (.eqRefl D)
    (total_error rootBody slotBody (one : PTm 2) N (pairT R x) (pairT k (pole R x k)) zero E D hD
      (pole_rows R N x k D E hD hE sep))

/-- **The real part of the root sum near one of its poles**:
`re (1/(x − R_k)) ≤ re Σ_{i<N} 1/(x − R_i) + N·E/D`. -/
theorem root_sum_real_part (R N x k D E : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le one E) (hk : Γ ⊢[PRAAx] lt k N)
    (sep : Γ ⊢[PRAAx] separated R N x k D E) :
    Γ ⊢[PRAAx] upper (fstT (pole R x k)) (fstT (rootSum R N x)) (N*E) D :=
  upper_of_radius _ _ _ _ (radius_symmetric _ _ _ _
    (GaussianCoordinateRadius.coordinates (rootSum R N x) (pole R x k) (N*E) D hD
      (root_sum_near_pole R N x k D E hD hE hk sep)).andE₁)

/-- **The dominant term at a real point to the right of a real root.** If `1/(x − R_k)` is the
natural number `E` (`x = R_k + η`, `η = 1/E`) and every other root is at distance at least
`D·η = D/E` from `x`, then `E ≤ re Σ_{i<N} 1/(x − R_i) + N·E/D`: the real part of the root sum is at
least `(1 − N/D)/η`. -/
theorem root_sum_real_dominant (R N x k D E : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le one E) (hk : Γ ⊢[PRAAx] lt k N)
    (hη : Γ ⊢[PRAAx] pole R x k ≐ naturalPoint E)
    (sep : Γ ⊢[PRAAx] separated R N x k D E) :
    Γ ⊢[PRAAx] upper (fstT (naturalPoint E)) (fstT (rootSum R N x)) (N*E) D :=
  upper_congr (congrFst hη) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (root_sum_real_part R N x k D E hD hE hk sep)

#print axioms root_sum_near_pole
#print axioms root_sum_real_part
#print axioms root_sum_real_dominant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSignDominance
