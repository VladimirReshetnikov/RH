import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullJetResidue

/-! A positive denominator supplies its own prime valuation when clearing
a signed jet residue. A vanishing jet requires no valuation comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra exports
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val pw_pos')
open ValuationAdd (dvd_of_le_val le_val_of_dvd)
open ValuationMul (val_mul)
open TerminalJetDivisibility (degreeExponent fillingJet filling_jet_dvd)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem denominator_residue (p a B e t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hB : Γ ⊢[PRAAx] le one B)
    (ha : Γ ⊢[PRAAx] dvd (pw p e) a) (enough : Γ ⊢[PRAAx] le t (e + val p B)) :
    Γ ⊢[PRAAx] rem (a*B) (pw p t) ≐ zero := by
  ipra_cases (zero_or_succ a) as [az,an] with [hp,hB,ha,enough]
  · exact (congrAp2 remF (mul_eq_zero_of_left az) (.eqRefl _)).eqTrans (rem_zero _)
  · have eq := val_mul hp an (Common.pos_of_one_le hB)
    have l := add_le_add₂ (le_val_of_dvd hp.andE₁ an ha) (le_refl (val p B))
    exact dvd_of_le_val hp.andE₁ (le_congr (.eqRefl _) eq.eqSymm (le_trans enough l))

theorem signed_denominator_residue (negative imag : Bool) (F d T N : PTm 1) (G : ZB)
    (p L H y B : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hB : Γ ⊢[PRAAx] le one B)
    (labels : Γ ⊢[PRAAx] columnsLabelRange (inst1 F y) (inst1 d y) (inst1 N y))
    (radix : Γ ⊢[PRAAx] le (traceHeightSum (inst1 F y) (inst1 d y) (inst1 d y)) (inst1 T y))
    (small : Γ ⊢[PRAAx] lt (traceHeightSum (inst1 F y) (inst1 d y) (inst1 d y)) (pw p L))
    (enough : Γ ⊢[PRAAx] le (succ H) (degreeExponent p L (inst1 N y)
      (traceHeightSum (inst1 F y) (inst1 d y) (inst1 d y)) + val p B)) :
    Γ ⊢[PRAAx] signedResidue negative (pw p (succ H)) (zabs (fillingJet imag F d T N G y)*B) ≐ zero :=
  signed_residue_zero negative _ _
    (pw_pos' (Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁)) _)
    (denominator_residue _ _ _ _ _ hp hB
      (filling_jet_dvd imag F d T N G p L y hp labels radix small) enough)

#print axioms denominator_residue
#print axioms signed_denominator_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
