import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandShift

/-! A degree inside one block misses every other block. Only the quotient is needed to distinguish them. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem band_lt (W L j i : PTm n) (hj : Γ ⊢[PRAAx] lt j L) (hi : Γ ⊢[PRAAx] lt i W) :
    Γ ⊢[PRAAx] lt (W*j+i) (W*L) :=
  le_trans (le_congr (add_succ _ _) (mul_succ W j).eqSymm (add_le_add_left (W*j) hi))
    (mul_le_mul_left W hj)

theorem band_miss (q F W A j l : PTm n) (hw : Γ ⊢[PRAAx] le one W)
    (hl : Γ ⊢[PRAAx] lt l F) (miss : Γ ⊢[PRAAx] neg (j ≐ quo l W)) :
    Γ ⊢[PRAAx] entry (band q F W A (W*j)) l ≐ zero := by
  refine weighted_miss _ _ _ _ _ _ _ hl ?_
  ipra_enter [hi] with [hw,hl,miss] using [subst_bandData]
  ipra_scope i sh Δ shifting [q,F,W,A,j,l]
  refine (band_basis_at _ _ _ _ _ hl).eqTrans (eqb_of_ne (.impI (miss.wk.impE ?_)))
  exact (div_mod_unique_at (Common.pos_of_one_le hw.wk) Prf.hyp0 hi.wk).andE₁.eqSymm

theorem band_above (q F W A j l : PTm n) (hl : Γ ⊢[PRAAx] lt l F)
    (high : Γ ⊢[PRAAx] le (W*succ j) l) :
    Γ ⊢[PRAAx] entry (band q F W A (W*j)) l ≐ zero := by
  refine weighted_miss _ _ _ _ _ _ _ hl ?_
  ipra_enter [hi] with [hl,high] using [subst_bandData]
  ipra_scope i sh Δ shifting [F,W,A,j,l]
  have low := band_lt W' (succ j') j' i (le_refl _) hi
  refine (band_basis_at _ _ _ _ _ hl).eqTrans (eqb_of_ne (.impI ?_))
  exact (Common.ne_of_lt (lt_of_lt_of_le low high)).wk.impE Prf.hyp0.eqSymm

#print axioms band_lt
#print axioms band_miss
#print axioms band_above

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
