import IPRADerivations.Algebra.DividedPowers.RationalMapStep
import IPRADerivations.Algebra.DividedPowers.TableInduction
import IPRADerivations.Algebra.DividedPowers.TableLocalMap

/-! # One bounded induction for the two rational map errors

Restriction transports the two differential identities and the
equations of motion. The induction formula compares only the two
reduced tables with zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open RationalMap

private theorem shift_x_error (q F R S N A B X : PTm n) :
    Syn.shift (tableEval q F R S (succ N) (xError A B X)) =
      tableEval (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (succ (Syn.shift N))
        (xError (Syn.shift A) (Syn.shift B) (Syn.shift X)) := by
  rw [Syn.shift, subst_tableEval, PTm.subst_succ]
  rfl

private theorem shift_v_error (q F R S N B C v V : PTm n) :
    Syn.shift (tableEval q F R S (succ N) (vError B C v V)) =
      tableEval (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (succ (Syn.shift N))
        (vError (Syn.shift B) (Syn.shift C) (Syn.shift v) (Syn.shift V)) := by
  rw [Syn.shift, subst_tableEval, PTm.subst_succ]
  rfl

variable [ModularCoefficients] (c : TableContext Γ)

theorem rational_map_errors_zero (a x v X V A B C : PTm n) (μ : Carrier c)
    (hv : Γ ⊢[PRAAx] entry v zero ≐ coeffZero c.q c.F)
    (hX : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F)
    (hV : Γ ⊢[PRAAx] entry V zero ≐ coeffZero c.q c.F)
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (h : RationalMapData c a x v X V A B C μ) :
    let next := ofTable (atLength c (succ c.N))
    let run := tableEval c.q c.F c.R c.S (succ c.N)
    next (run (xError A B X)) = 0 ∧ next (run (vError B C v V)) = 0 := by
  apply table_pair_induct c
  intro φ ψ i
  dsimp only
  intro hi ex ev
  let b := atLength (shifted c φ ψ) i
  let f := stepMap c φ ψ i hi
  have data := rational_map_data_map c b f Syn.shift
    (step_map_table c φ ψ i hi) (step_map_slope c φ ψ i hi) h
  have init {Y : PTm n} (e : Γ ⊢[PRAAx] entry Y zero ≐ coeffZero c.q c.F) :
      φ :: ψ :: Γ.map Fm.shift ⊢[PRAAx] entry (Syn.shift Y) zero ≐ coeffZero b.q b.F := by
    have e' := Order.shift_eq e
    simp only [Syn.shift, subst_entry, subst_coeffZero, PTm.subst_zero] at e'
    exact e'.wk2
  have unit : φ :: ψ :: Γ.map Fm.shift ⊢[PRAAx] entry (Syn.shift B) zero ≐ coeffUnit b.q b.F b.R b.S := by
    have e := Order.shift_eq hB
    simp only [Syn.shift, subst_entry, subst_coeffUnit, PTm.subst_zero] at e
    exact e.wk2
  have gx := shift_x_error c.q c.F c.R c.S c.N A B X
  have gv := shift_v_error c.q c.F c.R c.S c.N B C v V
  rw [gx] at ex ⊢
  rw [gv] at ev ⊢
  exact rational_map_step b (succ (shifted c φ ψ).N) _ _ _ _ _ _ _ _ _ (Common.succ_le_succ hi)
    (init hv) (init hX) (init hV) (init hA) unit data ex ev

#print axioms rational_map_errors_zero

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
