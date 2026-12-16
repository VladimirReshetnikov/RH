import IPRADerivations.Combinatorics.WeightedTests.SpreadFixerScore

/-! # Bound the maximum weighted score by counting the selected indices -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (total restrict_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerChoice (mass)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerScore (terminal multiplier)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def capped (w : PTm 2) (G y L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶ le (inst2 w (var 0) (Syn.shift y)) (Syn.shift L))

ipra_subst capped [Syn.shift_subst,Syn.subst_shift]

theorem count_bound (f : PTm 2) (z : PTm n) {w : PTm 2} {G y L : PTm n}
    (h : Γ ⊢[PRAAx] capped w G y L) :
    Γ ⊢[PRAAx] le (total w f G y z) (ap2 (sumF f) G z * L) := by
  unfold total
  ipra_sum_lin on G [hi]
  ipra_rw [restrict_at w f _ _ _]
  exact mul_le_mul_left _ (h.allOpen.wk.impE hi)

theorem terminal_of_count (f rank : PTm 2) {w : PTm 2} {G b k y z i F A L : PTm n}
    (h : Γ ⊢[PRAAx] capped w G y L)
    (size : Γ ⊢[PRAAx] le (multiplier rank b k z i F * (ap2 (sumF f) G (pairT i z) * L)) A) :
    Γ ⊢[PRAAx] terminal w f rank G b k y z i F A :=
  le_trans (mul_le_mul_left _ (count_bound f (pairT i z) h)) size

#print axioms terminal_of_count

end LeanProofs.IPRA.Combinatorics.WeightedTests
