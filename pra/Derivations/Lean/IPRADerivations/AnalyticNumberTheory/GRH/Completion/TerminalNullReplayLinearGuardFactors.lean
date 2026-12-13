import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardTest

/-! Lower the precision of signed residue weights without clearing the denominator again. -/

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open VectorJet (rowVector factors fixedRow fixed_row_at cleared residue factors_at)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add rem_eq_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem negative_residue (q b c : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hb : Γ ⊢[PRAAx] le one b) (e : Γ ⊢[PRAAx] q ≐ b*c) :
    Γ ⊢[PRAAx] rem (monus q one) b ≐ rem (monus b one) b := by
  have pos := Common.pos_of_one_le hb
  refine rem_of_balanced_add pos ((add_comm _ _).eqTrans (eq_add_of_le hq).eqSymm)
    ((add_comm _ _).eqTrans (eq_add_of_le hb).eqSymm) (.eqRefl _) ?_
  exact rem_eq_of_eq pos (k₁ := one) (k₂ := c) (by ipra_rw [e]; ipra_ring)

theorem cleared_residue (p k K D t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k K) :
    Γ ⊢[PRAAx] rem (cleared (pw p K) D t) (pw p k) ≐
      rem (cleared (pw p k) D t) (pw p k) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have h := Common.pos_pw (Common.pos_of_two_le hp.andE₁) k
  have e := (congrAp2 powF (eq_add_of_le hk) (.eqRefl p)).eqTrans (pw_add _ _ _)
  have neg := negative_residue _ _ _ (pw_one_le pos _) (pw_one_le pos _) e
  exact rem_mul_congr h (.eqRefl _) (rem_add_congr h (.eqRefl _) (rem_mul_congr h neg (.eqRefl _)))

theorem factors_residue (T : PTm 2) (p k K J : PTm 1) (j x : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p x)) (hk : Γ ⊢[PRAAx] le (inst1 k x) (inst1 K x)) :
    let b := pw (inst1 p x) (inst1 k x)
    Γ ⊢[PRAAx] rem (inst2 (factors T p K J) j x) b ≐ rem (inst2 (factors T p k J) j x) b := by
  intro b
  rw [factors_at,factors_at]
  exact cleared_residue _ _ _ _ _ hp hk

#print axioms negative_residue
#print axioms cleared_residue
#print axioms factors_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
