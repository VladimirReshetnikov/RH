import IPRADerivations.Algebra.FiniteAlgebra.ResidueRowPair
import IPRADerivations.Core.InductTactics

/-!
# The determinant sign of the actual bounded row movement

Each live exchange negates the same reduced residue coordinate.
The whole movement gives its parity factor at any positive modulus.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueRowMovement

open_ipra exports
open HeckeColengthResidueRowPair (exchangeResidueRows subst_exchangeResidueRows)

set_option autoImplicit false

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def moveData (m i A : PTm k) : PTm k := pairT (pairT m i) A

ipra_subst moveData [subst_pairT]

private def moveBase : PTm 1 := sndT (var 0)

private def moveStep : PTm 3 :=
  exchangeResidueRows (var 1) (fstT (fstT (var 2))) (sndT (fstT (var 2)) + var 0)

/-- Perform (K) successive adjacent exchanges starting at row (i). -/
def moveResidueRow (A m i K : PTm k) : PTm k :=
  ap2 (rec2 moveBase moveStep) K (moveData m i A)

ipra_subst moveResidueRow [subst_ap2, subst_moveData]

theorem move_residue_row_zero (A m i : PTm k) :
    Γ ⊢[PRAAx] moveResidueRow A m i zero ≐ A := by
  refine (rec2_zero moveBase moveStep (moveData m i A)).eqTrans ?_
  ipra_eval [moveBase, moveData]

theorem move_residue_row_succ (A m i t : PTm k) :
    Γ ⊢[PRAAx] moveResidueRow A m i (succ t) ≐
      exchangeResidueRows (moveResidueRow A m i t) m (i+t) := by
  refine (rec2_succ moveBase moveStep t (moveData m i A)).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 moveStep t (moveResidueRow A m i t) (moveData m i A) ≐ _
  ipra_eval [moveStep, moveData, subst_exchangeResidueRows]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueRowMovement

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueRowSign

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (add_lt_left)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant residue_determinant_coordinate_reduced)
open LeanProofs.IPRA.AnalyticNumberTheory.ResidueSigns (residueSignBit subst_residueSignBit residue_sign_succ)
open HeckeColengthResidueRowPair (exchangeResidueRows exchange_by_sign)
open HeckeColengthResidueRowMovement (moveResidueRow subst_moveResidueRow move_residue_row_zero move_residue_row_succ)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)

set_option autoImplicit false
set_option maxHeartbeats 460000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def detAt (q T D U A m l : PTm k) : PTm k :=
  entry (residueDeterminant q T D U A m) l

ipra_subst detAt [subst_entry, subst_residueDeterminant]

private theorem det_congr (q T D U m l : PTm k) {A B : PTm k}
    (h : Γ ⊢[PRAAx] A ≐ B) : Γ ⊢[PRAAx] detAt q T D U A m l ≐ detAt q T D U B m l := by
  ipra_congr (detAt (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [.eqRefl q, .eqRefl T, .eqRefl D, .eqRefl U, h, .eqRefl m, .eqRefl l]

/-- A single adjacent row exchange multiplies the original
determinant coordinate by the residue of minus one. -/
theorem residue_determinant_exchange_sign (q T D U A m j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D) (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    let a := entry (residueDeterminant q T D U A m) l
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U (exchangeResidueRows A m j) m) l ≐ rem (monus q one * a) q := by
  have weight : Γ ⊢[PRAAx] residueSignBit q one ≐ monus q one := sel_one (.eqRefl one)
  exact (exchange_by_sign q T D U A m j l hq hl hj).eqTrans
    (congrAp2 remF (congrMul weight (.eqRefl _)) (.eqRefl q))

/-- The actual bounded row movement multiplies the literal
determinant coordinate by the sign of its number of exchanges. -/
theorem move_residue_row_determinant_sign (q T D U A m i N l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D) (hn : Γ ⊢[PRAAx] lt (i+N) m) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U (moveResidueRow A m i N) m) l ≐
      rem (residueSignBit q (par N) * entry (residueDeterminant q T D U A m) l) q := by
  ipra_induct_upto N using [subst_entry, subst_residueDeterminant, subst_moveResidueRow,
    subst_residueSignBit, rem, par, subst_ap1, subst_ap2]
  · have unit : Γ ⊢[PRAAx] residueSignBit q (par zero) ≐ one := sel_zero par_zero
    have start := det_congr q T D U m l (move_residue_row_zero (Γ := Γ) A m i)
    have unchanged := (congrAp2 remF ((congrMul unit (.eqRefl (detAt q T D U A m l))).eqTrans
      (one_mul _)) (.eqRefl q)).eqTrans (residue_determinant_coordinate_reduced q T D U A m l hq hl)
    exact start.eqTrans unchanged.eqSymm
  · ipra_step [ih, ht] with [hq, hl, hn] using [one]
    have active := lt_of_le_of_lt (add_lt_left (Syn.shift i) ht) hn
    let B := moveResidueRow (Syn.shift A) (Syn.shift m) (Syn.shift i) (var 0)
    have swapped := residue_determinant_exchange_sign _ (Syn.shift T) _ (Syn.shift U) B _ _ _ hq hl active
    refine (det_congr _ _ _ _ _ _ (move_residue_row_succ _ _ _ (var 0))).eqTrans (swapped.eqTrans ?_)
    exact (congrAp2 remF (congrMul (.eqRefl _) ih) (.eqRefl _)).eqTrans
      (residue_sign_succ _ (var 0) _ hq)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueRowSign
