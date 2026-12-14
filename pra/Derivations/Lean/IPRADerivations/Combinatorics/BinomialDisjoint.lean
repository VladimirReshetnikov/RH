import IPRADerivations.Combinatorics.FallingFactorial

/-! # Choosing two disjoint subsets in either order

The falling factorial of the total size splits at the first chosen
size. Cancel the two factorials only in natural arithmetic. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Combinatorics.Binomial

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (mul_cancel)
open LeanProofs.IPRA.Combinatorics.FallingFactorial (ff_add ff_binom)
open LeanProofs.IPRA.Combinatorics.StirlingPowers (ff congrFF)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i j : PTm n}

private theorem split_falling (bound : Γ ⊢[PRAAx] le (i+j) m) :
    Γ ⊢[PRAAx] ff m (i+j) ≐ (fact i * binom m i) * (fact j * binom (monus m i) j) := by
  have hi := le_trans (le_add_right i j) bound
  have hj : Γ ⊢[PRAAx] le j (monus m i) :=
    le_of_add_le_add_right (le_congr (add_comm i j) ((eq_add_of_le hi).eqTrans (add_comm _ _)) bound)
  exact (ff_add m i j).eqTrans (congrMul (ff_binom hi) (ff_binom hj))

theorem binom_disjoint (bound : Γ ⊢[PRAAx] le (i+j) m) :
    Γ ⊢[PRAAx] binom m i * binom (monus m i) j ≐ binom m j * binom (monus m j) i := by
  have swap := le_congr (add_comm i j) (.eqRefl _) bound
  have eq := (split_falling bound).eqSymm.eqTrans
    ((congrFF (.eqRefl m) (add_comm i j)).eqTrans (split_falling swap))
  refine mul_cancel (fact_pos i) (mul_cancel (fact_pos j) ?_)
  ipra_lc natEq eq

#print axioms binom_disjoint

end LeanProofs.IPRA.Combinatorics.Binomial
