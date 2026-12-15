import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerDegree

/-! Check containment by a scaled Kronecker equality, together with
the total degree bound that precludes radix carries. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalFillingKronecker (totalDegree substitutedExponent)
open TerminalFillingTraceLabelCounts (degreeCounts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pair_degree (N q x y : PTm n) (hx : Γ ⊢[PRAAx] lt x N) (hy : Γ ⊢[PRAAx] lt y N) :
    Γ ⊢[PRAAx] totalDegree (usage N (atom q x y)) N ≐ q + one := by
  refine (degree_charge _ _).eqTrans
    ((charge_usage _ _ _ (valid_atom _ _ _ _ hx hy)).eqTrans ((expense_atom _ _ _ _).eqTrans ?_))
  ipra_rw [units_at _ _ hx,units_at _ _ hy]
  ipra_ring

theorem pair_exponent (N b q x y : PTm n) (hx : Γ ⊢[PRAAx] lt x N) (hy : Γ ⊢[PRAAx] lt y N) :
    Γ ⊢[PRAAx] substitutedExponent (usage N (atom q x y)) b N ≐ q * pw b x + pw b y :=
  (exponent_charge _ _ _).eqTrans
    ((charge_usage _ _ _ (valid_atom _ _ _ _ hx hy)).eqTrans ((expense_atom _ _ _ _).eqTrans
      (congrAdd (congrMul (.eqRefl _) (powers_at _ _ _ hx)) (powers_at _ _ _ hy))))

theorem pair_scaled (p J N b q x y : PTm n)
    (hx : Γ ⊢[PRAAx] lt x N) (hy : Γ ⊢[PRAAx] lt y N) :
    Γ ⊢[PRAAx] kroneckerExponent p J b (usage N (atom q x y)) N ≐
      q * kroneckerWeight p J b x + kroneckerWeight p J b y := by
  refine (kronecker_scale _ _ _ _ _).eqTrans ((congrMul (.eqRefl _)
    (pair_exponent _ _ _ _ _ hx hy)).eqTrans ?_)
  unfold kroneckerWeight
  ipra_ring

theorem inside_scaled (p J A B N d e : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (small : Γ ⊢[PRAAx] le (totalDegree A N + totalDegree B N) d)
    (eq : Γ ⊢[PRAAx] kroneckerExponent p J (succ d) A N +
      kroneckerExponent p J (succ d) B N ≐ pw p J * e) :
    Γ ⊢[PRAAx] inside A (degreeCounts (succ d) e N) N := by
  refine inside_padded A B N d e small (Common.mul_cancel_eq
    (Common.pos_of_one_le (pw_one_le hp J)) ?_)
  refine (mul_add _ _ _).eqTrans (Prf.eqTrans ?_ eq)
  exact congrAdd (kronecker_scale _ _ _ _ _).eqSymm (kronecker_scale _ _ _ _ _).eqSymm

#print axioms pair_degree
#print axioms pair_exponent
#print axioms pair_scaled
#print axioms inside_scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
