import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetFillingCoefficients

/-! Reduction of a signed filling jet modulo the requested power.
No nonvanishing assumption is needed, including for the negative sign. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra exports
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_trans')
open Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (pw_pos')
open WeightedMangoldt (pw_dvd_pw)
open TerminalJetDivisibility (degreeExponent fillingJet filling_jet_dvd)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signedResidue (negative : Bool) (q a : PTm n) :=
  if negative then rem (monus q (rem a q)) q else rem a q

@[simp] theorem subst_signedResidue {l : ℕ} (σ : Fin n → PTm l) (negative : Bool) (q a : PTm n) :
    Syn.subst σ (signedResidue negative q a) =
      signedResidue negative (Syn.subst σ q) (Syn.subst σ a) := by
  cases negative <;> simp [signedResidue,rem]

theorem signed_residue_zero (negative : Bool) (q a : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (h : Γ ⊢[PRAAx] rem a q ≐ zero) :
    Γ ⊢[PRAAx] signedResidue negative q a ≐ zero := by
  cases negative
  · exact h
  · have e := (congrMonus (.eqRefl q) h).eqTrans (monus_zero q)
    refine (congrAp2 remF e (.eqRefl _)).eqTrans ?_
    exact (congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] q ≐ zero + q * one) (.eqRefl q)).eqTrans
      ((Division.div_mod_add_mul hq).andE₂.eqTrans (rem_zero q))

theorem filling_residue (imag : Bool) (F d T N : PTm 1) (G : ZB) (p L H y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (labels : Γ ⊢[PRAAx] columnsLabelRange (inst1 F y) (inst1 d y) (inst1 N y))
    (radix : Γ ⊢[PRAAx] le (traceHeightSum (inst1 F y) (inst1 d y) (inst1 d y)) (inst1 T y))
    (small : Γ ⊢[PRAAx] lt (traceHeightSum (inst1 F y) (inst1 d y) (inst1 d y)) (pw p L))
    (enough : Γ ⊢[PRAAx] le (succ H) (degreeExponent p L (inst1 N y)
      (traceHeightSum (inst1 F y) (inst1 d y) (inst1 d y)))) :
    Γ ⊢[PRAAx] rem (zabs (fillingJet imag F d T N G y)) (pw p (succ H)) ≐ zero := by
  have pos := Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁)
  exact dvd_trans' (pw_pos' pos _) (pw_pos' pos _) (pw_dvd_pw hp.andE₁ enough)
    (filling_jet_dvd imag F d T N G p L y hp labels radix small)

theorem signed_filling_residue (negative imag : Bool) (F d T N : PTm 1) (G : ZB) (p L H y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (labels : Γ ⊢[PRAAx] columnsLabelRange (inst1 F y) (inst1 d y) (inst1 N y))
    (radix : Γ ⊢[PRAAx] le (traceHeightSum (inst1 F y) (inst1 d y) (inst1 d y)) (inst1 T y))
    (small : Γ ⊢[PRAAx] lt (traceHeightSum (inst1 F y) (inst1 d y) (inst1 d y)) (pw p L))
    (enough : Γ ⊢[PRAAx] le (succ H) (degreeExponent p L (inst1 N y)
      (traceHeightSum (inst1 F y) (inst1 d y) (inst1 d y)))) :
    Γ ⊢[PRAAx] signedResidue negative (pw p (succ H)) (zabs (fillingJet imag F d T N G y)) ≐ zero :=
  signed_residue_zero negative _ _
    (pw_pos' (Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁)) _)
    (filling_residue imag F d T N G p L H y hp labels radix small enough)

#print axioms signed_residue_zero
#print axioms filling_residue
#print axioms signed_filling_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
