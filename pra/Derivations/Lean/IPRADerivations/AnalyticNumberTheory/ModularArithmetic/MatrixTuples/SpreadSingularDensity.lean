import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularDetection

/-! # The proportion of invertible tuples with adjustable precision

When (L + 1)s ≤ p − 1, at most one word in L + 1 is rejected.
Keep the denominator L in the bound on the ratio of all words to survivors. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadDualVolume (dimension matrices support)
open SpreadKrylov (perPlace count_places)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem density_ratio (p s L G D V : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hs : Γ ⊢[PRAAx] le ((L+one)*s) (pred p))
    (part : Γ ⊢[PRAAx] G+D ≐ V) (loss : Γ ⊢[PRAAx] le (pred p*D) (s*V)) :
    Γ ⊢[PRAAx] le (L*V) (G*(L+one)) := by
  refine Common.mul_cancel_le (Order.le_of_lt_succ (le_congr (.eqRefl _) (Common.pos_of_two_le hp) hp)) ?_
  ipra_rw [← part] at loss
  ipra_rw [← part]
  ipra_le 𝔞 (G+D)*sl hs + 𝔞 (L+one)*sl loss

theorem volume_ratio (p r k s L : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hs : Γ ⊢[PRAAx] le ((L+one)*s) (pred p)) :
    Γ ⊢[PRAAx] le (L * matrices p r k s) (survivors p (dimension r k) s * (L+one)) := by
  have hn : Γ ⊢[PRAAx] le one (dimension r k) := by unfold dimension; ipra_le!
  have f := filtered _ _ _ _ _ _ _ _ hp hn (sound p (dimension r k) s zero hp)
  have bad := count_dimension _ _ _ _ _ r k _ _ _ hp f
  exact density_ratio _ _ _ _ _ _ hp hs (partition rejects _ _) bad

theorem level_ratio (U X R Y : PTm 3) (A b h d V S ρ v B : PTm 2) (p r k t s H L : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hs : Γ ⊢[PRAAx] le ((L+one)*s) (pred p))
    (l : Γ ⊢[PRAAx] perPlace U X R Y A b h d V S ρ v B p r k t s)
    (card : Γ ⊢[PRAAx] le H (ap2 (prodF B) s t)) :
    Γ ⊢[PRAAx] le (L * (support p r k s * H)) (survivors p (dimension r k) s * (L+one)) :=
  le_trans (mul_le_mul_left _ (le_trans (mul_le_mul_left _ card)
    (count_places U X R Y A b h d V S ρ v B p r k t s hp l))) (volume_ratio _ _ _ _ _ hp hs)

#print axioms density_ratio
#print axioms volume_ratio
#print axioms level_ratio

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
