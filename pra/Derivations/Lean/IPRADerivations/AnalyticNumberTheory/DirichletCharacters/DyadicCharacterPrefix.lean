import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.CharPartialSums
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.DyadicCharacterIntervals
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ModArith

/-!
# Reducing periodic signed sums to one period

If the positive and negative parts have the same complete sum,
their difference over any prefix has the same magnitude as the
window of length given by the remainder at the same starting point.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DyadicCharacterPrefix

open_ipra
open DyadicCharacterIntervals (window windowAbs)
open AbsDiff (absd absd_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Equal full-period sums cancel exactly in the magnitude of the prefix. -/
theorem prefix_reduce (f g : PTm 2) (N q x : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (mean : Γ ⊢[PRAAx] ap2 (sumF f) q x ≐ ap2 (sumF g) q x) :
    Γ ⊢[PRAAx] absd (ap2 (sumF (perB f)) N (pairT q x))
        (ap2 (sumF (perB g)) N (pairT q x)) ≐
      windowAbs (perB f) (perB g) zero (rem N q) (pairT q x) :=
  (absd_congr (per_window_zero f N q x).eqSymm (per_window_zero g N q x).eqSymm).eqTrans
    (per_window_reduce f g zero N q x hq mean)

/-- Congruent starts give equal windows of every length. -/
theorem window_congr_residue (f : PTm 2) (s t L m x : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (same : Γ ⊢[PRAAx] rem s m ≐ rem t m) :
    Γ ⊢[PRAAx] window (perB f) s L (pairT m x) ≐ window (perB f) t L (pairT m x) := by
  refine sum_congr_bounded _ _ _ _ L ?_
  ipra_enter [_hi] with [hm, same] using [subst_pairT, subst_ap2]
  ipra_rw [offPer_at f (var 0 : PTm (n+1)) _ _ _, offPer_at f (var 0 : PTm (n+1)) _ _ _,
    rem_add_congr hm same (.eqRefl (rem (var 0) (Syn.shift m)))]

/-- Adding a multiple of the period to the start leaves every window unchanged. -/
theorem window_shift_period (f : PTm 2) (s N q x k : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] window (perB f) (s+q*k) N (pairT q x) ≐ window (perB f) s N (pairT q x) :=
  window_congr_residue f (s+q*k) s N q x hq (rem_add_mul' hq)

/-- Reading one whole period gives the complete sum at any starting point. -/
theorem whole_period (f : PTm 2) (s q x : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] window (perB f) s q (pairT q x) ≐ ap2 (sumF f) q x :=
  per_window_whole f s q x hq

/-- Equal period sums cancel from a signed window at any start. -/
theorem window_reduce (f g : PTm 2) (s N q x : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (mean : Γ ⊢[PRAAx] ap2 (sumF f) q x ≐ ap2 (sumF g) q x) :
    Γ ⊢[PRAAx] windowAbs (perB f) (perB g) s N (pairT q x) ≐
      windowAbs (perB f) (perB g) s (rem N q) (pairT q x) :=
  per_window_reduce f g s N q x hq mean

#print axioms prefix_reduce
#print axioms window_reduce
#print axioms window_congr_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DyadicCharacterPrefix
