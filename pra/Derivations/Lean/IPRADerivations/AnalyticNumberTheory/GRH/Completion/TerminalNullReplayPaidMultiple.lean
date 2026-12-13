import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayPaidWeighted

/-! Use a scalar in the common twist to meet a derivative row test before cancelling the row multiplicity. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at
  weightedVector subst_weightedVector weighted_vector_at)
open HeckeColengthResidueScalar (product_vector_scale_left scalar_vector_multiply)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open HeckeColengthNormalizedColumn (divisibleResidueRow subst_divisibleResidueRow)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open VectorJet (rowVector factors fixedRow fixed_row_at)

theorem twist_weighted {Δ : List (Fm PTm 1)} (p F S H A J i : PTm 1) (w : PTm 2) (B : PTm 3)
    (hp : Δ ⊢[PRAAx] prime p) (hF : Δ ⊢[PRAAx] le one F) :
    let q := pw p (succ H)
    Δ ⊢[PRAAx] liftMul p F S H A (weightedVector w (fixedRow B i) q F J (var 0)) ≐
      weightedVector w (fixedRow (twist p F S H A B) i) q F J (var 0) := by
  refine lift_weighted w (fixedRow B i) w (fixedRow (twist p F S H A B) i)
    p F S H A J (var 0) (var 0) hp hF ?_
  ipra_enter [_hj]
  refine .andI (.eqRefl _) ?_
  simp only [fixed_row_at,twist_at,MinorLift.substitute_slot,Syn.shift]
  exact .eqRefl _

theorem paid_twist_multiple {Δ : List (Fm PTm 1)} (p F S H A c m k J i : PTm 1)
    (T : PTm 2) (B : PTm 3) (hp : Δ ⊢[PRAAx] prime p) (hF : Δ ⊢[PRAAx] le one F)
    (hk : Δ ⊢[PRAAx] le k (succ H))
    (z : Δ ⊢[PRAAx] scalarVector (pw p k) F c (scalarVector (pw p k) F m
      (rowVector p k F T B J i)) ≐ sequence zero F zero) :
    Δ ⊢[PRAAx] scalarVector (pw p k) F m
      (rowVector p k F T (twist p F S H (scalarVector (pw p (succ H)) F c A) B) J i) ≐
      sequence zero F zero := by
  refine paid_weighted (factors T p k J) (fixedRow B i)
    (fixedRow (twist p F S H (scalarVector (pw p (succ H)) F c A) B) i)
    p F S H A c m J (var 0) k hp hF hk ?_ z
  exact twist_weighted p F S H (scalarVector (pw p (succ H)) F c A) J i (factors T p k J) B hp hF

#print axioms twist_weighted
#print axioms paid_twist_multiple

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
