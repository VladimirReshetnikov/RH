import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardFactors

/-! Compute every shorter cleared derivative row by coordinate reduction of one longer row. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open VectorJet (rowVector factors fixedRow)
open HeckeColengthResidueSums (coordinate_body_at scalarVector scalar_vector_at subst_scalarVector)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factors_coordinate (T f : PTm 2) (p k K J : PTm 1) (x F l : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p x)) (hk : Γ ⊢[PRAAx] le (inst1 k x) (inst1 K x))
    (hl : Γ ⊢[PRAAx] lt l F) :
    let q := pw (inst1 p x) (inst1 K x)
    let b := pw (inst1 p x) (inst1 k x)
    Γ ⊢[PRAAx] rem (entry (weightedVector (factors T p K J) f q F (inst1 J x) x) l) b ≐
      entry (weightedVector (factors T p k J) f b F (inst1 J x) x) l := by
  intro q b
  have pos := le_trans Common.one_le_two hp.andE₁
  have e := (congrAp2 powF (eq_add_of_le hk) (.eqRefl (inst1 p x))).eqTrans (pw_add _ _ _)
  refine (weighted_reduction _ _ _ _ _ _ _ _ _ (pw_one_le pos _) (pw_one_le pos _) e hl).eqTrans ?_
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans
    (Prf.eqTrans ?_ (weighted_vector_at _ _ _ _ _ _ _ hl).eqSymm)
  have h := Common.pos_pw (Common.pos_of_two_le hp.andE₁) (inst1 k x)
  refine rem_sum_congr _ _ _ _ _ h ?_
  ipra_enter [_hj] with [hp,hk] using [subst_inst1,Fermat.subst_prime]
  refine (congrAp2 remF (coordinate_body_at _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact (rem_mul_congr (Common.pos_pw (Common.pos_of_two_le hp.andE₁) _) (factors_residue T p k K J _ _ hp hk) (.eqRefl _)).eqTrans
    (congrAp2 remF (coordinate_body_at _ _ _ _ _).eqSymm (.eqRefl _))

theorem row_residue {Δ : List (Fm PTm 1)} (p F k K J i : PTm 1) (T : PTm 2) (B : PTm 3) (l : PTm 1)
    (hp : Δ ⊢[PRAAx] prime p) (hk : Δ ⊢[PRAAx] le k K) (hl : Δ ⊢[PRAAx] lt l F) :
    Δ ⊢[PRAAx] rem (entry (rowVector p K F T B J i) l) (pw p k) ≐
      entry (rowVector p k F T B J i) l := by
  have e := factors_coordinate T (fixedRow B i) p k K J (var 0) F l
    (by rw [slot_inst]; exact hp) (by rw [slot_inst,slot_inst]; exact hk) hl
  simp only [slot_inst] at e
  exact e

#print axioms factors_coordinate
#print axioms row_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
