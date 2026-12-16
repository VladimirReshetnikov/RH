import IPRADerivations.Combinatorics.WeightedTests.SpreadFixerCardinality

/-! # Estimate one part of a selected set by cardinality

A uniform cap is needed only for the labelled part. The other
part may be much larger and is charged by its actual weight. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (total restrict restrict_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerChoice (mass)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerScore (terminal multiplier)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerAbsorption (split remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def portion (w f h : PTm 2) (N x z u : PTm n) :=
  total (restrict w f) h N (pairT x z) u

ipra_subst portion

theorem portion_cap (f h : PTm 2) (z u : PTm n) {w : PTm 2} {N x L : PTm n}
    (cap : Γ ⊢[PRAAx] capped w N x L) :
    Γ ⊢[PRAAx] le (portion w f h N x z u) (total f h N z u*L) := by
  unfold portion total
  ipra_sum_lin on N [hi]
  ipra_rw [restrict_at (restrict w f) h _ _ _,restrict_at f h _ _ _,restrict_at w f _ _ _]
  exact le_congr (mul_assoc _ _ _) (.eqRefl _) (mul_le_mul_left _ (cap.allOpen.wk.impE hi))

theorem terminal_of_split {w f rank h : PTm 2} {N b k x z i u v D s : PTm n}
    (cap : Γ ⊢[PRAAx] capped w N x (D*(two*s)))
    (size : Γ ⊢[PRAAx] le (num 4*multiplier rank b k z i v*total f h N (pairT i z) u) (N*s))
    (rest : Γ ⊢[PRAAx] le (two*(multiplier rank b k z i v*
      portion w f (remainder h) N x (pairT i z) u)) (D*(N*(s*s)))) :
    Γ ⊢[PRAAx] terminal w f rank N b k x z i v (D*(N*(s*s))) := by
  have part := portion_cap f h (pairT i z) u cap
  have cover := split (Γ := Γ) (restrict w f) h N (pairT x (pairT i z)) u
  let P := multiplier rank b k z i v
  have cost : Γ ⊢[PRAAx] le (two*(P*portion w f h N x (pairT i z) u)) (D*(N*(s*s))) := by
    unfold P
    ipra_le 2*𝔞 (multiplier rank b k z i v)*sl part + 𝔞 D*𝔞 s*sl size
  unfold terminal mass total
  apply Common.mul_cancel_le Common.one_le_two
  exact le_trans (mul_le_mul_left two (mul_le_mul_left P cover))
    (by unfold P at *; unfold portion at rest cost; ipra_le sl rest + sl cost)

#print axioms terminal_of_split

end LeanProofs.IPRA.Combinatorics.WeightedTests
