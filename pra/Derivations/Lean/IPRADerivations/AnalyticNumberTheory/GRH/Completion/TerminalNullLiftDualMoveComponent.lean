import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualMove
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualTermCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualEmpty
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualWordLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstHomogeneity

/-! Lowering an occupied input digit gives the full component recurrence over output digits. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)
open Fermat (subst_prime)
open LiftSubst (count subst_count product subst_product product_count product_term product_exponent
  product_vector term subst_term vector subst_vector exponent subst_exponent)
open LiftSubst (expanded homogeneous homogeneous_expansion subst_homogeneous)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open MinorSubst (degreeWord subst_degreeWord)
open HeckeColengthResidueSums (weightedVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unchanged_lower (d N a i k : PTm n)
    (w : Γ ⊢[PRAAx] degreeWord d N a (succ k))
    (room : Γ ⊢[PRAAx] le (succ k) d) (hi : Γ ⊢[PRAAx] lt i N)
    (pos : Γ ⊢[PRAAx] le one (digitAt d N a i)) :
    Γ ⊢[PRAAx] unchanged (degreeCounts (succ d) a N) (degreeCounts (succ d) (lower d a i) N) N i := by
  unfold unchanged
  ipra_enter [hj,ne] with [w,room,hi,pos] using [subst_degreeWord,subst_degreeCounts,subst_lower,subst_digitAt]
  exact (digit_lower_other _ _ _ _ _ _ w room hi pos hj ne).eqSymm

theorem expanded_degree (p F S H M d N U a k : PTm n)
    (w : Γ ⊢[PRAAx] degreeWord d N a k) (room : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] homogeneous d U (expanded p F S H M d U N a) k := by
  have h := homogeneous_expansion p F S H M d U (degreeCounts (succ d) a N) N
    (le_congr w.andE₂.eqSymm (.eqRefl _) room)
  ipra_rw [w.andE₂.eqSymm] using [subst_homogeneous]
  exact h

theorem component_step (p F S H M d N U a b i k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (wa : Γ ⊢[PRAAx] degreeWord d N a (succ k))
    (wb : Γ ⊢[PRAAx] degreeWord d U b (succ k))
    (room : Γ ⊢[PRAAx] le (succ k) d) (hi : Γ ⊢[PRAAx] lt i N)
    (pos : Γ ⊢[PRAAx] le one (digitAt d N a i)) :
    Γ ⊢[PRAAx] component p F S H M d N U a b ≐
      weightedVector termWeight termVector (pw p (succ H)) F U
        (termData p F S H (expanded p F S H M d U N (lower d a i)) M d U i b) := by
  have same := unchanged_lower d N a i k wa room hi pos
  have bump := (digit_lower_same d N a i k wa room hi pos).eqSymm
  have w := lower_word d N a i k wa room hi pos
  have h := expanded_degree p F S H M d N U _ k w (le_trans (le_succ_self k) room)
  refine (move p F S H M d U (degreeCounts (succ d) a N) (degreeCounts (succ d) (lower d a i) N)
    N i b hp hF hi bump same).eqTrans ?_
  exact coeff_product_linear p F S H (expanded p F S H M d U N (lower d a i)) M d U i b k hp hF h wb room

#print axioms unchanged_lower
#print axioms expanded_degree
#print axioms component_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
