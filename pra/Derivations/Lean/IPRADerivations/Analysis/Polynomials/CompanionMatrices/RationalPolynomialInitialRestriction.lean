import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianInitialRestriction
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalPolynomialRightApproximation

/-! # Changing the initial space of a polynomial matrix chain

At step zero multiply the matrix on the right by the integer
inclusion of the smaller space. All later matrices keep their
dimensions and tolerance. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramVariation (entriesClose subst_entriesClose)
open LeanProofs.IPRA.Signum (sg sg_zero)
open GaussianIntegerCells (integerRect)
open GaussianMatrixEnergy (firstStep)
open RationalArithmetic (select select_one select_zero subst_select)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D : PTm n}

def firstAction (j A U r b s m : PTm n) :=
  select (sg j) (rightAction A U r b s m) A

def firstPrecision (j U b s D : PTm n) :=
  select (sg j) (rightPrecision U b s D) D

ipra_subst firstAction [subst_select,subst_rightAction,sg]
ipra_subst firstPrecision [subst_select,subst_rightPrecision,sg]

private theorem sign_zero {j : PTm n} (h : Γ ⊢[PRAAx] j ≐ zero) :
    Γ ⊢[PRAAx] sg j ≐ zero :=
  (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) h)).eqTrans sg_zero

theorem firstPrecision_pos (j U b s : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (firstPrecision j U b s D) := by
  unfold firstPrecision
  ipra_cases (eq_or_ne j zero) as [start,later] with [hd]
  · exact le_congr (.eqRefl _) (select_zero _ _ _ (sign_zero start)).eqSymm (rightPrecision_pos U b s hd)
  · have h := Common.sg_of_one_le (OrderTactics.one_le_of_ne_zero later)
    exact le_congr (.eqRefl _) (select_one _ _ _ h).eqSymm hd

theorem first_error (j A U r b s m z X : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] (j ≐ zero) ⟶ integerRect U b s)
    (near : Γ ⊢[PRAAx] entriesClose (matrixAt A r b m z) X r b one (firstPrecision j U b s D)) :
    Γ ⊢[PRAAx] entriesClose (matrixAt (firstAction j A U r b s m) r (select (sg j) s b) m z)
      (firstStep j X U r b s) r (select (sg j) s b) one D := by
  unfold firstAction firstStep
  unfold firstPrecision at near
  ipra_cases (eq_or_ne j zero) as [start,later] with [hm,hd,hu,near]
  · have h := sign_zero start
    ipra_rw [select_zero _ _ _ h] at near using [subst_entriesClose]
    ipra_rw [select_zero _ _ _ h,select_zero _ _ _ h,select_zero _ _ _ h] using [subst_entriesClose,subst_matrixAt]
    exact right_error A U r b s m z X D hm hd (hu.impE start) near
  · have h := Common.sg_of_one_le (OrderTactics.one_le_of_ne_zero later)
    ipra_rw [select_one _ _ _ h] at near using [subst_entriesClose]
    ipra_rw [select_one _ _ _ h,select_one _ _ _ h,select_one _ _ _ h] using [subst_entriesClose,subst_matrixAt]
    exact near

#print axioms subst_firstAction
#print axioms subst_firstPrecision
#print axioms firstPrecision_pos
#print axioms first_error

end LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms
