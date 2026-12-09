import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ValuePathSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LargeValueGerm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LogDerivGermCauchy
import IPRADerivations.Foundations.DyadicGain

/-!
# A large germ of the logarithmic derivative from a failed floor and a margin point

Notation of `ValuePathSearch`: a datum `x`, programs `P = table(x)` (a coefficient table of length
`d+1`, `d = deg(x) ≥ 1`), radii `R = R(x) ≥ 1`, `S = S(x) ≥ 1`, threshold `thr(x)`, start
`u_0 = z0(x)` and step `h = h(x)` of the segment `u_j = u_0 + j·h` in the normalised coordinate, and
the search index `k = largeIndex (capTable table deg R S) thr (segment z0 h) N x`. The found point
of the original coordinate is `w = (R/S)·u_k`.

**`large_germ_of_cap`.** Suppose, besides `u, v, c, b, f, s ≥ 1` and `r(p+1) ≤ p·s`,

* the cap      `|P(w')| ≤ M` for `|w'| ≤ 2R`         (`diskCap P (2R) 1 M 1`);
* the segment  `|u_0|, |u_N| ≤ r/s`, `|h| ≤ a/b`;
* the margin   `|P((R/S)·u_0)| ≥ u/v`     (a grid point that passed its floor);
* the small value `|P((R/S)·u_N)| ≤ e/f`  (the failed floor);
* the gap      `e·v·(c+2)^N < u·c^N·f`;
* the payments `a·thr·(c+2) ≤ b`, `a·K_M·(v(c+2))·(c+2)^N ≤ u·b²·c^N` with
  `K_M = M(p+1)²·a·(p+1)` (those of `ValuePathSearch.large_log_deriv_of_cap`), and the threshold
  payment `(A+1)·R ≤ S·thr`.

Then `k < N` and, with the precision `K = germPrecision M v c N = M·(v·(c+2)^N)` (a program of the
data, no search), the germ table `G = germTable P d K (1/P(w))` of `P'/P` about `w` (reference
value `1/P(w)`, `LogDerivGermPoint`) satisfies

    |G(w)| ≥ A,    |P(w)| ≥ (u c^N)/(v (c+2)^N),    |w| ≤ (R p)/(S (p+1)).

Proof. `ValuePathSearch.large_log_deriv_of_cap` gives `k < N`, the margin at `w`, `|w| ≤ Rp/(S(p+1))`
and `|P'/P(w)| ≥ S·thr/R ≥ A+1`. One cap on `|w'| ≤ 2R` serves twice: shrunk to `|w'| ≤ R/S`
(`R ≤ 2R·S`, `cap_shrink`) it is the cap of `large_log_deriv_of_cap`; as it stands it gives the
slope `|P'(w)| ≤ M` by `LogDerivGermCauchy.disk_slope` with `L = R`, `E = S`, since
`|w| ≤ Rp/(S(p+1)) ≤ R/S` (`point_fit`). Then
`LargeValueGerm.germ_large_at` reads the large value on the germ, the precision
`M·V ≤ 2^(M·V+1)` (`V = v(c+2)^N`) being `c ≤ 2^c` (`DyadicGain.amplitude_absorb`).

What a caller must supply (every one an explicit argument, nothing else is assumed):
* `hP`, `hd`, `hR`, `hS`: the length of the table, `d ≥ 1`, `R, S ≥ 1`;
* `cap`: the disk cap of the table on `|w'| ≤ 2R` (from the evaluator table bounds);
* `inside0`, `insideN`, `hh`, `hρ`: the position of the two endpoints and the step (finite checks);
* `start`: the margin at the grid point `(R/S)u_0` that passed its floor;
* `small`: the small value at `(R/S)u_N`, the failed floor;
* `gap`, `slopePay`, `remainderPay`, `thrPay`: inequalities between natural numbers;
* `hu, hv, hc, hb, hf, hs`: positivity.

Not proved here: all of the above are hypotheses. The germ is the germ of `P'/P` for the table `P`
about the found point; identifying it with the germ read by the off-axis test is not done here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ValueGermCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (evaluate positive_product qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (reciprocal)
open FinitePolePilotChain (diskCap disk_cap_at subst_diskCap)
open LargeValueChain (logDeriv)
open LargeValueSearch (largeIndex)
open LargeValueStep (lower_weaken)
open LogDerivGermPoint (germTable)
open LogDerivGermCauchy (disk_slope)
open LargeValueGerm (germ_large_at)
open ValuePathSegment (segPoint segment)
open ValuePathSearch (capTable large_log_deriv_of_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A cap on a disk gives the cap on any smaller disk: `R/S ≤ R'/S'`. -/
theorem cap_shrink (P R S R' S' M D : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hS' : Γ ⊢[PRAAx] le one S') (fit : Γ ⊢[PRAAx] le (R*S') (R'*S))
    (cap : Γ ⊢[PRAAx] diskCap P R' S' M D) : Γ ⊢[PRAAx] diskCap P R S M D := by
  unfold diskCap
  ipra_enter [hw] with [hS,hS',fit,cap] using [subst_diskCap]
  exact disk_cap_at _ _ _ _ _ _ cap (bounded_radius_mono _ _ _ _ _ hS hS' fit hw)

/-- `R/S ≤ 2R/1` for `S ≥ 1`. -/
theorem radius_fit (R S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le (R*one) ((two*R)*S) := by
  have hX : Γ ⊢[PRAAx] le one (two*S) := positive_product _ _ Common.one_le_two hS
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right R hX)

/-- `Rp/(S(p+1)) ≤ R/S`. -/
theorem point_fit (R S p : PTm n) : Γ ⊢[PRAAx] le ((R*p)*S) (R*(S*succ p)) :=
  le_congr (.eqRefl _) (by ipra_ring) (le_add_right (R*p*S) (R*S))

/-- The precision of the germ: `M·(v·(c+2)^N)` geometric terms. -/
def germPrecision (M v c N : PTm n) : PTm n := M*(v*pw (succ (succ c)) N)

/-- `X ≤ 2^(X+1)`. -/
theorem precision_pays (X : PTm n) : Γ ⊢[PRAAx] le X (unit (succ X)) :=
  le_trans (le_succ_self X) (amplitude_absorb (succ X))

/-- **The large germ at the found point.** See the module documentation. -/
theorem large_germ_of_cap (table deg R S thr z0 h : PTm 1) (M p a b c u v N e f r s A x : PTm n)
    (hP : Γ ⊢[PRAAx] length (inst1 table x) ≐ succ (inst1 deg x))
    (hd : Γ ⊢[PRAAx] le one (inst1 deg x))
    (hR : Γ ⊢[PRAAx] le one (inst1 R x)) (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (cap : Γ ⊢[PRAAx] diskCap (inst1 table x) (two*inst1 R x) one M one)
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
        (u*(b*b)*pw c N))
    (thrPay : Γ ⊢[PRAAx] le ((A+one)*(inst1 R x*one)) (inst1 S x*inst1 thr x*one)) :
    Γ ⊢[PRAAx] lt (largeIndex (capTable table deg R S) thr (segment z0 h) N x) N ⋏
      (lower (evaluate (germTable (inst1 table x) (inst1 deg x) (germPrecision M v c N)
          (reciprocal (evaluate (inst1 table x) (qmul (radiusPoint (inst1 R x) (inst1 S x))
            (segPoint (inst1 z0 x) (inst1 h x)
              (largeIndex (capTable table deg R S) thr (segment z0 h) N x))))))
          (qmul (radiusPoint (inst1 R x) (inst1 S x))
            (segPoint (inst1 z0 x) (inst1 h x)
              (largeIndex (capTable table deg R S) thr (segment z0 h) N x)))) A one ⋏
        (lower (evaluate (inst1 table x) (qmul (radiusPoint (inst1 R x) (inst1 S x))
            (segPoint (inst1 z0 x) (inst1 h x)
              (largeIndex (capTable table deg R S) thr (segment z0 h) N x))))
            (u*pw c N) (v*pw (succ (succ c)) N) ⋏
          bounded (qmul (radiusPoint (inst1 R x) (inst1 S x))
            (segPoint (inst1 z0 x) (inst1 h x)
              (largeIndex (capTable table deg R S) thr (segment z0 h) N x)))
            (inst1 R x*p) (inst1 S x*succ p))) := by
  have smallCap : Γ ⊢[PRAAx] diskCap (inst1 table x) (inst1 R x) (inst1 S x) M one :=
    cap_shrink _ _ _ _ _ _ _ hS (le_refl one) (radius_fit _ _ hS) cap
  have res := large_log_deriv_of_cap table deg R S thr z0 h M p a b c u v N e f r s x hP hR hS
    smallCap hu hv hc hb hf hs hρ inside0 insideN hh start small gap slopePay remainderPay
  have hc₂ : Γ ⊢[PRAAx] le one (succ (succ c)) := Common.one_le_succ (succ c)
  have hE : Γ ⊢[PRAAx] le one (inst1 S x*succ p) :=
    positive_product _ _ hS (Common.one_le_succ p)
  have near : Γ ⊢[PRAAx] bounded (qmul (radiusPoint (inst1 R x) (inst1 S x))
      (segPoint (inst1 z0 x) (inst1 h x)
        (largeIndex (capTable table deg R S) thr (segment z0 h) N x))) (inst1 R x) (inst1 S x) :=
    bounded_radius_mono _ _ _ _ _ hE hS (point_fit _ _ _) res.andE₂.andE₂.andE₂
  have slope := disk_slope _ _ _ _ M _ hP hd hR hS cap near
  have big := lower_weaken _ (A+one) one _ _ (le_refl one)
    (positive_product _ _ hR (le_refl one)) thrPay res.andE₂.andE₂.andE₁
  have germ := germ_large_at _ _ (germPrecision M v c N) _ (u*pw c N) (v*pw (succ (succ c)) N)
    M A hP hd (positive_product _ _ hu (pw_one_le hc N)) (positive_product _ _ hv (pw_one_le hc₂ N))
    res.andE₂.andE₁ slope big (precision_pays _)
  exact .andI res.andE₁ (.andI germ (.andI res.andE₂.andE₁ res.andE₂.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ValueGermCap
