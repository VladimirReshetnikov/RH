import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalDeterminantRemainder

/-! Compute one radius for both matrices in the determinant variation
bound by taking the finite maximum of cell Horner bounds over a
fixed disk, then adding the entry error. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossEntryBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FiniteQueryDemand (finiteMaximum finiteMaximum_at subst_finiteMaximum)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianCharacteristicFactorBounds (entryBounds rowBounds entryDistances entry_distance_at subst_entryDistances)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono_one)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono norm_from_distance_same)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalVariableHornerBudget (size subst_size)
open GaussianScalarDeterminant (evaluatedTable evaluated_lookup subst_evaluatedTable)
open RationalDeterminantRemainder (horner)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "length" => Foundations.SequenceComposition.length

def cellCost (A R r j : PTm n) := size (cell A r j) R (length (cell A r j))
def inner : PTm 2 :=
  cellCost (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)
def row (A k R r : PTm n) := finiteMaximum inner k (pairT A (pairT R r))
def outer : PTm 2 :=
  row (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)
def cost (A k R : PTm n) := finiteMaximum outer k (pairT A (pairT k R))

ipra_subst cellCost [subst_cell,subst_size,Foundations.SequenceComposition.subst_length]
ipra_subst row [subst_finiteMaximum]
ipra_subst cost [subst_finiteMaximum]

theorem below (A k R r j : PTm n) (hr : Γ ⊢[PRAAx] lt r k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] le (cellCost A R r j) (cost A k R) := by
  have h := snd_pair (Γ := Γ) A (pairT R r)
  have g := snd_pair (Γ := Γ) A (pairT k R)
  apply le_trans (b := row A k R r)
  · refine le_congr ?_ (.eqRefl _) (finiteMaximum_at inner (x := pairT A (pairT R r)) hj)
    ipra_congr (cellCost (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [fst_pair A (pairT R r),h.fstE,h.sndE,.eqRefl j] using [inst2,inner,subst_cellCost]
  · refine le_congr ?_ (.eqRefl _) (finiteMaximum_at outer (x := pairT A (pairT k R)) hr)
    ipra_congr (row (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [fst_pair A (pairT k R),g.fstE,g.sndE,.eqRefl r] using [inst2,outer,subst_row]

theorem at_cell (A k R w r j : PTm n) (hw : Γ ⊢[PRAAx] bounded w R one)
    (hr : Γ ⊢[PRAAx] lt r k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] bounded (cell (evaluatedTable A k w) r j) (cost A k R) one :=
  bounded_radius_mono_one (below A k R r j hr hj)
    (bound_congr (evaluated_lookup A k w r j hr hj).eqSymm (.eqRefl _) (.eqRefl _) (horner _ R w hw))

theorem both (A k R w X E t : PTm n) (hw : Γ ⊢[PRAAx] bounded w R one)
    (near : Γ ⊢[PRAAx] entryDistances (evaluatedTable A k w) X k E (unit t)) :
    Γ ⊢[PRAAx] entryBounds (evaluatedTable A k w) k (E+cost A k R) ⋏ entryBounds X k (E+cost A k R) := by
  unfold entryBounds rowBounds
  refine .andI ?_ ?_
  · ipra_enter [hr,hj] with [hw] using [subst_bounded,subst_cell,subst_evaluatedTable,subst_cost]
    exact bounded_radius_mono_one (le_add_left _ _) (at_cell _ _ _ _ _ _ hw hr hj)
  · ipra_enter [hr,hj] with [hw,near]
      using [subst_bounded,subst_cell,subst_evaluatedTable,subst_cost,subst_entryDistances,subst_unit]
    ipra_scope [r,j] sh Δ shifting [A,k,R,w,X,E,t]
    have small := entry_distance_at _ _ _ _ _ _ _ near hr hj
    have short := distance_radius_mono _ _ _ _ _ _ (unit_positive t') (le_refl one)
      (mul_le_mul_left E' (unit_positive t')) small
    exact norm_from_distance_same (le_refl one) (distance_symmetric _ _ _ _ (le_refl one) short)
      (at_cell A' k' R' w' r j hw hr hj)

#print axioms below
#print axioms both

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossEntryBound

namespace LeanProofs.IPRA.Analysis.GaussianPolynomialTableBounds

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossEntryBound
  (cellCost cost subst_cellCost subst_cost below at_cell both)

end LeanProofs.IPRA.Analysis.GaussianPolynomialTableBounds
