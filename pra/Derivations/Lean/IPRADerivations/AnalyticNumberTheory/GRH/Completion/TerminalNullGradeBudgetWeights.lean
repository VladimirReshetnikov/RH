import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetDigits

/-! Use the same charge computation to read total degree and the
Kronecker exponent. These measurements commute with ledger addition. -/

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
open private degreeBody degree_body_at exponentBody exponent_body_at from
  IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def units (N : PTm n) := sequence (one : PTm 2) N zero
def powers (N b : PTm n) := sequence (pw (var 1) (var 0)) N b
ipra_subst units
ipra_subst powers

theorem units_at (N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (units N) i ≐ one := by
  refine (sequence_decode _ hi).eqTrans ?_
  ipra_eval [one]

theorem powers_at (N b i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (powers N b) i ≐ pw b i := by
  refine (sequence_decode _ hi).eqTrans ?_
  ipra_eval [pw,subst_ap2]

theorem degree_charge (A N : PTm n) :
    Γ ⊢[PRAAx] totalDegree A N ≐ TerminalJetChain.charge (units N) A N := by
  apply sum_congr_bounded
  ipra_enter [hi] using [subst_pairT,subst_units]
  rw [degree_body_at]
  exact ((TerminalJetChain.charge_at _ _ _).eqTrans
    ((congrMul (units_at _ _ hi) (.eqRefl _)).eqTrans (one_mul _))).eqSymm

theorem exponent_charge (A N b : PTm n) :
    Γ ⊢[PRAAx] substitutedExponent A b N ≐ TerminalJetChain.charge (powers N b) A N := by
  apply sum_congr_bounded
  ipra_enter [hi] using [subst_pairT,subst_powers]
  refine (exponent_body_at _ _ _).eqTrans ?_
  exact ((TerminalJetChain.charge_at _ _ _).eqTrans
    ((congrMul (powers_at _ _ _ hi) (.eqRefl _)).eqTrans (mul_comm _ _))).eqSymm

def measured (f : PTm 2) (N C x k : PTm n) := ap2 (sumF (assess f)) k (params N C x)
ipra_subst measured

theorem degree_ledger (f : PTm 2) (N x k : PTm n) :
    Γ ⊢[PRAAx] totalDegree (ledger f N x k) N ≐ measured f N (units N) x k :=
  (degree_charge _ _).eqTrans (charge_ledger _ _ _ _ _)

theorem exponent_ledger (f : PTm 2) (N b x k : PTm n) :
    Γ ⊢[PRAAx] substitutedExponent (ledger f N x k) b N ≐ measured f N (powers N b) x k :=
  (exponent_charge _ _ _).eqTrans (charge_ledger _ _ _ _ _)

theorem measured_inside (f : PTm 2) (N x k B d e : PTm n)
    (small : Γ ⊢[PRAAx] le (measured f N (units N) x k + totalDegree B N) d)
    (eq : Γ ⊢[PRAAx] measured f N (powers N (succ d)) x k + substitutedExponent B (succ d) N ≐ e) :
    Γ ⊢[PRAAx] inside (ledger f N x k) (degreeCounts (succ d) e N) N :=
  inside_padded _ B _ _ _ (le_congr (congrAdd (degree_ledger _ _ _ _).eqSymm (.eqRefl _))
    (.eqRefl _) small) ((congrAdd (exponent_ledger _ _ _ _ _) (.eqRefl _)).eqTrans eq)

#print axioms units_at
#print axioms powers_at
#print axioms degree_charge
#print axioms exponent_charge
#print axioms degree_ledger
#print axioms exponent_ledger
#print axioms measured_inside

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
