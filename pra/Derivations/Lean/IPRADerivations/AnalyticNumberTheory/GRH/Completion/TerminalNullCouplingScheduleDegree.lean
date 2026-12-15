import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSchedulePicks

/-! Recover the cutoff degree by summing the fixed degree in each block. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Foundations.PowerBlocks
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.SumTactics (sum_const_of)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution

theorem scheduled_block (p E A J T L i : PTm n)
    (h : Γ ⊢[PRAAx] scheduled p A J T L) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] totalDegree (entry (factorDegrees p J T L E) i) (pw p (entry J i)) ≐
      couplingDegree p (entry E (entry A i)) (entry J i) := by
  unfold couplingDegree
  refine Prf.eqTrans ?_ (mul_comm _ _)
  refine sum_const_of degreeBody _ _ _ ?_
  ipra_enter [hv] with [h,hi] using [subst_scheduled,subst_factorDegrees,subst_entry]
  rw [degree_body_at]
  ipra_scope v sh Δ shifting [p,E,A,J,T,L,i]
  have e := entry_congr (.eqRefl E') (scheduled_at p' A' J' T' L' i' v h hi hv)
  refine (factor_degree_at p' J' T' L' E' i' v hi hv).eqTrans ?_
  exact (congrSucc (congrAp2 powF e (.eqRefl p'))).eqTrans (succ_eq_add_one _)

theorem scheduled_degree (p E A J T L : PTm n)
    (h : Γ ⊢[PRAAx] scheduled p A J T L) :
    Γ ⊢[PRAAx] wordDegree p J T L E ≐ couplingTotal p (chosenExponents E A L) J L := by
  unfold wordDegree mass totalDegree couplingTotal
  refine sum_congr_bounded degreeBody couplingBody _ _ _ ?_
  ipra_enter [hi] with [h] using [subst_scheduled,subst_blockMap,subst_factorDegrees,subst_chosenExponents]
  rw [degree_body_at]
  ipra_scope i sh Δ shifting [p,E,A,J,T,L]
  refine (block_grade_at p' J' (factorDegrees p' J' T' L' E') L' i hi).eqTrans ?_
  refine (scheduled_block p' E' A' J' T' L' i h hi).eqTrans ?_
  refine Prf.eqTrans ?_ (coupling_body_at p' (chosenExponents E' A' L') J' i).eqSymm
  unfold couplingDegree
  exact congrMul (congrAdd (congrAp2 powF (chosen_exponents_at E' A' L' i hi).eqSymm (.eqRefl _))
    (.eqRefl _)) (.eqRefl _)

#print axioms scheduled_block
#print axioms scheduled_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
