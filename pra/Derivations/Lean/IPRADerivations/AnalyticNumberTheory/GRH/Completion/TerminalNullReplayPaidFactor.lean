import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardRows

/-! Transfer a scalar carried by the common multiplier onto the tested vector. Keep the row multiplicity outside the twisted product. -/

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

open private scalar_congr from
  IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicWeightedProduct

theorem paid_factor (p F S H A B c : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] liftMul p F S H (scalarVector (pw p (succ H)) F c A) B ≐
      scalarVector (pw p (succ H)) F c (liftMul p F S H A B) := by
  have fields := lift_fields (Γ := Γ) p F S H
  dsimp only [liftMul]
  ipra_rw [fields.andE₁,fields.andE₂] using [subst_scalarVector,HeckeColengthResidueAlgebra.subst_productVector]
  exact product_vector_scale_left _ _ _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) _)

theorem paid_product (p F S H A B c m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] scalarVector q F m (liftMul p F S H (scalarVector q F c A) B) ≐
      liftMul p F S H A (scalarVector q F (c*m) B) := by
  intro q
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  refine (scalar_congr q F (.eqRefl m) (paid_factor p F S H A B c hp)).eqTrans ?_
  refine (scalar_vector_multiply q F m c _ hq).eqTrans ?_
  refine (scalar_congr q F (mul_comm m c) (lift_comm p F S H A B hp hF)).eqTrans ?_
  exact (paid_factor p F S H B A (c*m) hp).eqSymm.eqTrans (lift_comm _ _ _ _ _ _ hp hF)

#print axioms paid_factor
#print axioms paid_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
