import IPRADerivations.Algebra.DividedPowers.RationalMapData
import IPRADerivations.Algebra.DividedPowers.TableUnitStep
import IPRADerivations.Algebra.DividedPowers.TableInitial

/-! # Advance both equations for a rational map by one row

The derivatives of the two errors vanish after multiplication
by B at the preceding precision. Its constant coefficient is the
unit, so this determines the next two coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1340000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open RationalMap

variable [ModularCoefficients] (c : TableContext Γ)

theorem rational_map_step (M a x v X V A B C : PTm n) (μ : Carrier c)
    (hM : Γ ⊢[PRAAx] le (succ c.N) M)
    (hv : Γ ⊢[PRAAx] entry v zero ≐ coeffZero c.q c.F)
    (hX : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F)
    (hV : Γ ⊢[PRAAx] entry V zero ≐ coeffZero c.q c.F)
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (h : RationalMapData c a x v X V A B C μ)
    (ex : ofTable c (tableEval c.q c.F c.R c.S M (xError A B X)) = 0)
    (ev : ofTable c (tableEval c.q c.F c.R c.S M (vError B C v V)) = 0) :
    let next := ofTable (atLength c (succ c.N))
    let run := tableEval c.q c.F c.R c.S M
    next (run (xError A B X)) = 0 ∧ next (run (vError B C v V)) = 0 := by
  have pos := table_modulus_pos c
  have big := le_trans (Common.one_le_succ _) hM
  have ix := table_eval_initial _ _ c.R c.S M (xError A B X) pos c.hF big ⟨Or.inr hX, hA⟩
  have iv := table_eval_initial _ _ c.R c.S M (vError B C v V) pos c.hF big ⟨Or.inr hV, Or.inr hv⟩
  have step := error_tangents (ofTable c) (slope c) a x v X V μ A B C
    h.first h.second h.source h.targetX h.targetV
    ((of_table_eval c M _ (le_of_lt hM)).symm.trans ex)
    ((of_table_eval c M _ (le_of_lt hM)).symm.trans ev)
  refine ⟨table_unit_step c B _ hB ix ex ?_, table_unit_step c B _ hB iv ev ?_⟩
  · rw [slope_eval c M _ hM]
    exact step.1
  · rw [slope_eval c M _ hM]
    exact step.2

#print axioms rational_map_step

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
