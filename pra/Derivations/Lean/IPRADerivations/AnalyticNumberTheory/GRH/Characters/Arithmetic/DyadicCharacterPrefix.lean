import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CharPartialSums
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.DyadicCharacterIntervals

/-!
# Reducing a periodic signed prefix to one period

If the positive and negative parts have the same complete sum,
their difference over any prefix has the same magnitude as the
initial window of length given by the remainder.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DyadicCharacterPrefix

open_ipra
open DyadicCharacterIntervals (window windowAbs)
open AbsDiff (absd absd_congr absd_shift_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The whole-period part and the zero-start remainder of a periodic prefix. -/
private theorem prefix_split (f : PTm 2) (N q x : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] ap2 (sumF (perB f)) N (pairT q x) ≐
      quo N q*ap2 (sumF f) q x + ap2 (sumF f) (rem N q) x := by
  ipra_rw [cps_split f hq N x, per_aligned_sum f (quo N q) x hq (.eqRefl _)
    (le_of_lt (Multiplicative.rem_lt' hq N))]

/-- Equal full-period sums cancel exactly in the magnitude of the prefix. -/
theorem prefix_reduce (f g : PTm 2) (N q x : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (mean : Γ ⊢[PRAAx] ap2 (sumF f) q x ≐ ap2 (sumF g) q x) :
    Γ ⊢[PRAAx] absd (ap2 (sumF (perB f)) N (pairT q x))
        (ap2 (sumF (perB g)) N (pairT q x)) ≐
      windowAbs (perB f) (perB g) zero (rem N q) (pairT q x) := by
  refine (absd_congr (prefix_split f N q x hq) (prefix_split g N q x hq)).eqTrans ?_
  have small := le_of_lt (Multiplicative.rem_lt' hq N)
  unfold windowAbs window
  ipra_rw [← mean, per_aligned_sum f zero x hq (mul_zero q).eqSymm small,
    per_aligned_sum g zero x hq (mul_zero q).eqSymm small]
  have cancel := absd_shift_eq (Γ := Γ) (ap2 (sumF f) (rem N q) x) (ap2 (sumF g) (rem N q) x)
    (quo N q*ap2 (sumF f) q x)
  ipra_transport cancel with [add_comm _ _, add_comm _ _]

#print axioms prefix_reduce

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DyadicCharacterPrefix
