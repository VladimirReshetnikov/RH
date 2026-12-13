import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleClearedEstimate

/-! Direction variables for the column determinant product in Count.lean.
The address depends on the site, height, column ordinal and target row.
Columns with identical height at a given site use the same variables. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst pair_snd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slotCount (Q N : PTm n) := Q*N*N*N
ipra_subst slotCount

def columnSlot (N s h k b : PTm n) := ((s*N+h)*N+k)*N+b
ipra_subst columnSlot

theorem column_slot_lt (Q N s h k b : PTm n) (hs : Γ ⊢[PRAAx] lt s Q)
    (hh : Γ ⊢[PRAAx] lt h N) (hk : Γ ⊢[PRAAx] lt k h) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] lt (columnSlot N s h k b) (slotCount Q N) :=
  Order.mul_add_lt_mul (Order.mul_add_lt_mul (Order.mul_add_lt_mul hs hh) (lt_of_lt_of_le hk (le_of_lt hh))) hb

private theorem split_slot {N x y i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (e : Γ ⊢[PRAAx] x*N+i ≐ y*N+j) : Γ ⊢[PRAAx] (x ≐ y) ⋏ (i ≐ j) := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ i) hi)
  exact .andI ((pair_fst pos hi).eqSymm.eqTrans
    ((congrAp2 quoF e (.eqRefl _)).eqTrans (pair_fst pos hj)))
    ((pair_snd pos hi).eqSymm.eqTrans ((congrAp2 remF e (.eqRefl _)).eqTrans (pair_snd pos hj)))

theorem column_slot_injective (N s t h r k l a b : PTm n)
    (hh : Γ ⊢[PRAAx] lt h N) (hr : Γ ⊢[PRAAx] lt r N)
    (hk : Γ ⊢[PRAAx] lt k h) (hl : Γ ⊢[PRAAx] lt l r)
    (ha : Γ ⊢[PRAAx] lt a N) (hb : Γ ⊢[PRAAx] lt b N)
    (e : Γ ⊢[PRAAx] columnSlot N s h k a ≐ columnSlot N t r l b) :
    Γ ⊢[PRAAx] (s ≐ t) ⋏ (h ≐ r) ⋏ (k ≐ l) ⋏ (a ≐ b) := by
  have u := split_slot ha hb e
  have v := split_slot (lt_of_lt_of_le hk (le_of_lt hh)) (lt_of_lt_of_le hl (le_of_lt hr)) u.andE₁
  have w := split_slot hh hr v.andE₁
  exact .andI w.andE₁ (.andI w.andE₂ (.andI v.andE₂ u.andE₂))

#print axioms column_slot_lt
#print axioms column_slot_injective

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
