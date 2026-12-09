import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinDirichletPrefix
import IPRADerivations.Foundations.PowerTactics

/-!
# The panels of the Mellin quadrature are covered by the source cutoff

The prime Mellin quadrature (`PrimeRemainderMellinPrimeTranspose.prime_quadrature_transposed`) sums over
the panels `i < panels g T x = (T − 1)·b` (`b = 2^v` the node denominator) and asks the hypothesis `cover`:
for every such `i`, the integer cutoff `⌊a_i/b⌋ + 1` of the node `a_i = b + offset + i` is at most the
source cutoff `N`. With the zero offset, `a_i = b + i < b + (T − 1)·b = T·b`, so `⌊a_i/b⌋ < T`, and the
cutoff is at most `T`.

* `cutoff_at_panel`: `rightCutoff(a_i, b) ≤ T` for `i < panels g T x`, at the zero offset and `1 ≤ T`.
* `cover_of_cutoff`: `covers g (panels g T x) x` from the zero offset, `1 ≤ T` and `T ≤ N`; in the
  schedules `T = E^W` and `N = E^W` (`DecayScheduleFeasible`, hypothesis `cutoff`).

Not proved here: nothing beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayGridCover

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open PrimeRemainderDyadicCutoffBound (rightCutoff)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen)
open PrimeRemainderMellinDirichletPrefix (panels mesh_ends_at_cutoff)
open PrimeRemainderMellinPrimeTranspose (covers)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst PrimeRemainderMellinDirichletPrefix.panels [nodeDen, subst_scalarAt, GaussianCoefficientNameBounds.subst_unit]

/-- **One panel.** At the zero offset, the integer cutoff of the node `b + i`, `i < (T − 1)·b`, is at
most `T`. -/
theorem cutoff_at_panel (g : Grid) (T i x : PTm n)
    (zeroOffset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hT : Γ ⊢[PRAAx] le one T) (hi : Γ ⊢[PRAAx] lt i (panels g T x)) :
    Γ ⊢[PRAAx] le (rightCutoff (nodeNum g i x) (nodeDen g x)) T := by
  have hb : Γ ⊢[PRAAx] le one (nodeDen g x) := unit_positive _
  have hq : Γ ⊢[PRAAx] le (nodeDen g x*quo (nodeNum g i x) (nodeDen g x)) (nodeNum g i x) :=
    Division.mul_quo_le (Common.pos_of_one_le hb)
  have ea : Γ ⊢[PRAAx] nodeNum g i x ≐ nodeDen g x+(scalarAt g.offset x+i) := .eqRefl _
  have eT : Γ ⊢[PRAAx] nodeDen g x+panels g T x ≐ T*nodeDen g x := mesh_ends_at_cutoff g T x hT
  have hi' : Γ ⊢[PRAAx] le (succ i) (panels g T x) := hi
  have hlt : Γ ⊢[PRAAx] le (succ (nodeDen g x*quo (nodeNum g i x) (nodeDen g x))) (nodeDen g x*T) := by
    ipra_le! with [hq, ea, eT, hi', zeroOffset]
  exact Order.lt_of_mul_lt_mul_left hlt

/-- **The panels are covered** by a source cutoff at least `T`. -/
theorem cover_of_cutoff (g : Grid) (T x : PTm n)
    (zeroOffset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hT : Γ ⊢[PRAAx] le one T) (hTN : Γ ⊢[PRAAx] le T (scalarAt g.source.cutoff x)) :
    Γ ⊢[PRAAx] covers g (panels g T x) x := by
  unfold covers
  ipra_enter [hi] with [zeroOffset, hT, hTN] using [subst_scalarAt, subst_panels, PTm.subst_zero]
  exact le_trans (cutoff_at_panel g _ (var 0) _ zeroOffset hT hi) hTN

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayGridCover
