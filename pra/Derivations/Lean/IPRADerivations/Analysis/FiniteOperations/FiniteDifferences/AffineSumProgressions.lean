import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffineSumTable
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.ProgressionSignCounts

/-! # Interlaced sign counts for signed sums of products in iPRA

The sign test follows the signed sum, so cancellations between
products are included. The number of summands, the common degree,
the length, the spacing and both offsets are arithmetic terms. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.AffineDifference

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.IntOrder (selector selector_congr)
open GeneratedModels (of_derivation)
open ModelCompleteness (pra_of_models)
open NaturalDistance (absd)
open RowVariation (sign sign_at sampledSum sample inst2_sample progression progression_at inst2_selector)

def sumCount (A B C : ZT 2) (d R q r L : PTm 1) :=
  sampledSum (sign (sumTable A B C d R)) q r L

theorem sample_sign {Γ : List (Fm PTm 1)} (A B C : ZT 2) (d R q r i : PTm 1) :
    Γ ⊢[PRAAx] inst2 (sample (sign (sumTable A B C d R)) (progression q r)) i (var 0) ≐
      selector (total A B C d R zero (q*i+r) (var 0)) := by
  rw [inst2_sample,progression_at,sign_at,inst2_selector]
  exact selector_congr (sum_entry _ _ _ _ _ _ _)

theorem sum_progressions (A B C : ZT 2) (d R q r s L : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all (le r q ⟶ le s q ⟶
      le (absd (sumCount A B C d R q r L) (sumCount A B C d R q s L)) d) := by
  refine pra_of_models (.all (.qf ⟨trivial,trivial,trivial⟩)) fun M x => ?_
  have hx : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
  rw [hx]
  intro hr hs
  exact (sum_differences M x A B C d R (q*L)).progressions
    (q := q) (r := r) (s := s) (L := L) hr hs (of_derivation .nil (le_refl _))

#print axioms sample_sign
#print axioms sum_progressions

end LeanProofs.IPRA.Analysis.AffineDifference
