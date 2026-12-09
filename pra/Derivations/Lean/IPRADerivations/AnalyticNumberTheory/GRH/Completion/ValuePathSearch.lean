import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ValuePathSegment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ValuePathCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LargeValueSearch

/-!
# The large-value search on a straight segment under a disk cap

Notation of `LargeValueSearch`, `ValuePathSegment` and `ValuePathCap`. The data are programs of a
datum `x`: a table `P = table(x)` of length `d+1` (`d = deg(x)`), radii `R = R(x)`, `S = S(x)`,
a threshold `A = thr(x)`, a start `u_0 = z0(x)` and a step `h = h(x)`, all `PTm 1`. Write
`Q = capTable table deg R S`, `Q(u) = P((R/S)·u)`, for the dilated table, and
`u_k = u_0 + k·h` (`segment z0 h`) for the segment in the normalised coordinate.

**`large_log_deriv_of_cap`.** Suppose (with `c₂ = c + 2`, all of `u, v, c, b, f, s ≥ 1`,
`R, S ≥ 1`)

* the disk cap `|P(w)| ≤ M` on `|w| ≤ R/S`;
* the two endpoints `u_0`, `u_N` of the segment lie in the disk `|u| ≤ r/s` with
  `r(p+1) ≤ p s`, and `|h| ≤ a/b`;
* the margin `|P((R/S)·u_0)| ≥ u/v` and the small value `|P((R/S)·u_N)| ≤ e/f`, with the gap
  `e·v·c₂^N < u·c^N·f`;
* the payments `a·A·c₂ ≤ b` and `a·K_M·(v c₂)·c₂^N ≤ u·b²·c^N`, `K_M = M(p+1)²·a·(p+1)`.

Then the search index `k = largeIndex Q thr (segment z0 h) N x` satisfies `k < N` and, at the
point `w = (R/S)·u_k` of the original coordinate,

    |P(w)| ≥ (u c^N)/(v c₂^N),    |P'(w)/P(w)| ≥ (S·A)/R,    |w| ≤ (R p)/(S (p+1)).

The chain hypotheses of `LargeValueSearch.large_log_deriv` are discharged by
`ValuePathSegment.segment_chain` (convexity of the disk), its coefficient bound by
`ValuePathCap.coefficients_of_cap` (finite Cauchy estimate on the circle of radius `R/S`), and the
conclusion is read back through `ValuePathCap.large_after_dilation` (the factor `S/R`).

Not proved here: the remaining hypotheses are explicit arguments: the disk cap, the position of the
two endpoints (a finite check), the margin at the start and the small value at the end, the gap
inequality and the two payments (explicit inequalities between natural numbers), and the length of
the table.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ValuePathSearch

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianEuclideanResidualRadius (coefficientBounds)
open GaussianRationalHorner (evaluate qmul qadd_canonical)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (bounded)
open GaussianRationalPolynomialDilation (dilated subst_dilated)
open GaussianRationalReciprocal (bound_congr bounded_product)
open FinitePolePilotChain (diskCap)
open LargeValueChain (logDeriv)
open LargeValueSearch (largeIndex large_log_deriv)
open ValuePathSegment (segPoint segment segment_at segment_chain segment_disk)
open ValuePathCap (coefficients_of_cap value_dilation large_after_dilation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The dilated table `Q(u) = P((R/S)·u)` as a program of the datum. -/
def capTable (table deg R S : PTm 1) : PTm 1 := dilated table deg (radiusPoint R S)

theorem capTable_at (table deg R S : PTm 1) (x : PTm n) :
    inst1 (capTable table deg R S) x =
      dilated (inst1 table x) (inst1 deg x) (radiusPoint (inst1 R x) (inst1 S x)) := by
  simp only [capTable, inst1, subst_dilated, subst_radiusPoint]

/-- **The large-value search on a segment under a disk cap.** See the module documentation. -/
theorem large_log_deriv_of_cap (table deg R S thr z0 h : PTm 1) (M p a b c u v N e f r s x : PTm n)
    (hP : Γ ⊢[PRAAx] length (inst1 table x) ≐ succ (inst1 deg x))
    (hR : Γ ⊢[PRAAx] le one (inst1 R x)) (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (cap : Γ ⊢[PRAAx] diskCap (inst1 table x) (inst1 R x) (inst1 S x) M one)
    (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v) (hc : Γ ⊢[PRAAx] le one c)
    (hb : Γ ⊢[PRAAx] le one b) (hf : Γ ⊢[PRAAx] le one f) (hs : Γ ⊢[PRAAx] le one s)
    (hρ : Γ ⊢[PRAAx] le (r*succ p) (p*s))
    (inside0 : Γ ⊢[PRAAx] bounded (segPoint (inst1 z0 x) (inst1 h x) zero) r s)
    (insideN : Γ ⊢[PRAAx] bounded (segPoint (inst1 z0 x) (inst1 h x) N) r s)
    (hh : Γ ⊢[PRAAx] bounded (inst1 h x) a b)
    (start : Γ ⊢[PRAAx] lower (evaluate (inst1 table x)
      (qmul (radiusPoint (inst1 R x) (inst1 S x)) (segPoint (inst1 z0 x) (inst1 h x) zero))) u v)
    (small : Γ ⊢[PRAAx] bounded (evaluate (inst1 table x)
      (qmul (radiusPoint (inst1 R x) (inst1 S x)) (segPoint (inst1 z0 x) (inst1 h x) N))) e f)
    (gap : Γ ⊢[PRAAx] lt (e*(v*pw (succ (succ c)) N)) (u*pw c N*f))
    (slopePay : Γ ⊢[PRAAx] le (a*inst1 thr x*succ (succ c)) b)
    (remainderPay : Γ ⊢[PRAAx]
      le (a*(M*succ p*succ p*a*succ p)*(v*succ (succ c))*pw (succ (succ c)) N)
        (u*(b*b)*pw c N)) :
    Γ ⊢[PRAAx] lt (largeIndex (capTable table deg R S) thr (segment z0 h) N x) N ⋏
      (lower (evaluate (inst1 table x) (qmul (radiusPoint (inst1 R x) (inst1 S x))
          (segPoint (inst1 z0 x) (inst1 h x) (largeIndex (capTable table deg R S) thr (segment z0 h) N x))))
          (u*pw c N) (v*pw (succ (succ c)) N) ⋏
        (lower (logDeriv (inst1 table x) (qmul (radiusPoint (inst1 R x) (inst1 S x))
            (segPoint (inst1 z0 x) (inst1 h x) (largeIndex (capTable table deg R S) thr (segment z0 h) N x))))
            (inst1 S x*inst1 thr x) (inst1 R x*one) ⋏
          bounded (qmul (radiusPoint (inst1 R x) (inst1 S x))
            (segPoint (inst1 z0 x) (inst1 h x) (largeIndex (capTable table deg R S) thr (segment z0 h) N x)))
            (inst1 R x*p) (inst1 S x*succ p))) := by
  have hQ : Γ ⊢[PRAAx] coefficientBounds (inst1 (capTable table deg R S) x) M := by
    rw [capTable_at table deg R S x]
    exact coefficients_of_cap _ _ _ _ _ hP hS cap
  have chain := segment_chain z0 h p a b r s N x hs hb hρ inside0 insideN hh
  have start' : Γ ⊢[PRAAx] lower (evaluate (inst1 (capTable table deg R S) x)
      (inst2 (segment z0 h) zero x)) u v := by
    rw [capTable_at table deg R S x, segment_at z0 h zero x]
    exact lower_congr (value_dilation _ _ _ _ _ hP).eqSymm (.eqRefl _) (.eqRefl _) start
  have small' : Γ ⊢[PRAAx] bounded (evaluate (inst1 (capTable table deg R S) x)
      (inst2 (segment z0 h) N x)) e f := by
    rw [capTable_at table deg R S x, segment_at z0 h N x]
    exact bound_congr (value_dilation _ _ _ _ _ hP).eqSymm (.eqRefl _) (.eqRefl _) small
  have res := large_log_deriv (capTable table deg R S) thr (segment z0 h) M p a b c u v N e f x hQ
    hu hv hc hb hf chain start' small' gap slopePay remainderPay
  rw [capTable_at table deg R S x,
    segment_at z0 h (largeIndex (capTable table deg R S) thr (segment z0 h) N x) x] at res
  have hk := res.andE₁
  have hk' : Γ ⊢[PRAAx] le (succ (largeIndex (capTable table deg R S) thr (segment z0 h) N x)) N := hk
  have hN : Γ ⊢[PRAAx] le one N := le_trans (Common.one_le_succ _) hk'
  have disk := segment_disk _ _ _ _ _ _ _ hs hN (le_of_lt hk) hρ inside0 insideN
  exact .andI hk
    (.andI (lower_congr (value_dilation _ _ _ _ _ hP) (.eqRefl _) (.eqRefl _) res.andE₂.andE₁)
      (.andI (large_after_dilation _ _ _ _ _ _ _ hP hR hS (le_refl one) (qadd_canonical _ _)
          res.andE₂.andE₂)
        (bounded_product _ _ _ _ _ _ hS (Common.one_le_succ p) (radius_bounded _ _ hS) disk)))

#print axioms large_log_deriv_of_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ValuePathSearch
