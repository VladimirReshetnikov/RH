import IPRADerivations.Core.ScaledSumOrder
import IPRADerivations.Foundations.NaturalHistogram

/-! # Summing along a map with bounded multiplicities

If no value occurs more than r times, the sum of its weights along
the map is at most r times the sum over the whole target. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.NaturalHistogram

open_ipra
open FamilyComposition (mapFamily)
open NaturalGram (dot terms_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_le_of_count_le (f g : PTm 2) (N J x y r : PTm n)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      lt (inst2 g (var 0) (Syn.shift y)) (Syn.shift N)))
    (cap : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (count g (Syn.shift J) (Syn.shift y) (var 0)) (Syn.shift r))) :
    Γ ⊢[PRAAx] le (ap2 (sumF (mapFamily f g)) J (pairT x y)) (r * ap2 (sumF f) N x) := by
  refine le_congr (weighted_count f g N J x y fit) (.eqRefl _) ?_
  unfold dot
  apply sum_le_scaled_sum
  ipra_enter [hi]
  exact le_congr (terms_at _ _ _ _ _).eqSymm (mul_comm _ _)
    (mul_le_mul_left _ (cap.allOpen.wk.impE hi))

#print axioms sum_le_of_count_le

end LeanProofs.IPRA.Foundations.NaturalHistogram
