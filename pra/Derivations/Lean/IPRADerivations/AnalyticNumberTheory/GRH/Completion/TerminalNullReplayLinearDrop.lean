import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearTwisted

/-! Reduce a weighted vector by one digit after summation, keeping the lifted terms fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector weighted_vector_at weightedCoordinate coordinateBody
  coordinate_body_at scalarVector scalar_vector_at)
open VectorJet (residue subst_residue fixedColumn fixed_column_at weights weights_at combine)
open Primes (prime)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSubst (volume)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem residue_step (p k t : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] rem (residue (pw p k) t) (pw p k) ≐
      rem (residue (pw p (succ k)) t) (pw p k) := by
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) k
  have small := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have big := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ k)
  refine rem_add_congr pos (.eqRefl _) (rem_mul_congr pos ?_ (.eqRefl _))
  refine rem_eq_of_eq pos (k₁ := p) (k₂ := one) ?_
  ipra_lc natEq (eq_add_of_le big) - natEq (eq_add_of_le small) - natEq (pw_succ p k)

theorem weights_step (p k : PTm 1) (w X : PTm 2) (x i l : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p x)) :
    let q := pw (inst1 p x) (inst1 k x)
    Γ ⊢[PRAAx] rem (inst2 (coordinateBody (weights p k w) X) i (pairT x l)) q ≐
      rem (inst2 (coordinateBody (weights p (succ k) w) X) i (pairT x l)) q := by
  intro q
  refine (congrAp2 remF (coordinate_body_at _ _ _ _ _) (.eqRefl q)).eqTrans
    (Prf.eqTrans ?_ (congrAp2 remF (coordinate_body_at _ _ _ _ _) (.eqRefl q)).eqSymm)
  refine rem_mul_congr (Common.pos_pw (Common.pos_of_two_le hp.andE₁) _) ?_ (.eqRefl _)
  simp only [weights_at]
  exact residue_step _ _ _ hp

theorem combine_step {Δ : List (Fm PTm 1)} (p k F N : PTm 1) (w X : PTm 2) (l : PTm 1)
    (hp : Δ ⊢[PRAAx] prime p) (hl : Δ ⊢[PRAAx] lt l F) :
    Δ ⊢[PRAAx] entry (combine p k F N w X) l ≐
      rem (entry (combine p (succ k) F N w X) l) (pw p k) := by
  unfold combine
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans
    (Prf.eqTrans ?_ (congrAp2 remF (weighted_vector_at _ _ _ _ _ _ _ hl) (.eqRefl _)).eqSymm)
  have pos := Common.pos_of_two_le hp.andE₁
  refine Prf.eqTrans ?_ (VectorGrid.lower pos (le_succ_self k)
    (Division.rem_idempotent (Common.pos_pw pos (succ k)))).eqSymm
  refine rem_sum_congr _ _ _ _ _ (Common.pos_pw pos k) ?_
  ipra_enter [hi] with [hp] using [Fermat.subst_prime,subst_pairT]
  have es := MinorLift.substitute_slot p
  unfold Syn.shift at es
  rw [← es] at hp
  have e := weights_step p k w X (var 1 : PTm 2) (var 0) (Syn.shift l) hp
  simpa only [MinorLift.substitute_slot,Syn.shift] using e

#print axioms residue_step
#print axioms weights_step
#print axioms combine_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
