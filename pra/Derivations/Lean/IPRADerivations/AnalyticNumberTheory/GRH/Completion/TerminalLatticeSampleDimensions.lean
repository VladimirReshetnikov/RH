import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSquareTest
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePolynomialDual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramDimensions

/-! # Full coefficient rank certifies the four dimensions of a sample

The coefficient system first gives a positive row count. The dual on
a preliminary grid then detects a coordinate and a group element. The
test at label zero does not require a certificate for conjugation. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalGeneratorFilling (filling)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

theorem coefficient_dimensions (a : Data 1) (L r K : PTm 1)
    (ha : Γ ⊢[PRAAx] admissible a)
    (hx : Γ ⊢[PRAAx] le one a.support)
    (hr : Γ ⊢[PRAAx] le one r ⋏ le r a.columns)
    (hf : Γ ⊢[PRAAx] filling a.filling a.rows a.coordinates K)
    (h : Γ ⊢[PRAAx] coefficientRank a L r) :
    Γ ⊢[PRAAx] (le one a.rows ⋏ le one a.classes) ⋏ le one a.coordinates ⋏ le one a.group := by
  have hk := le_trans hr.andE₁ hr.andE₂
  have positive := Common.one_le_mul _ _ hk ha.andE₁
  have rows : Γ ⊢[PRAAx] le one (a.rows*a.classes) :=
    OrderTactics.one_le_of_mul_left (le_trans positive (RationalLocalLattice.width_le h))
  have hb := OrderTactics.one_le_of_mul_left rows
  have hc := OrderTactics.one_le_of_mul_right rows
  have dual := computed_dual a L r ha.andE₁ h
  have early := earlier_of_polynomial a L r K _ zero zero ha hb hc hx hr.andE₂ hf ha.andE₁ dual
  exact .andI (.andI hb hc)
    (TerminalReferenceGram.positive_dimensions _ _ _ _ _ _ hb hk early.andE₁)

#print axioms coefficient_dimensions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
