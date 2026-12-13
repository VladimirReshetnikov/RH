import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRejectedProgram

/-! Read the projected coordinate at valid retained words and zero
at all other words. The common factor is applied after the complete product. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qzero subst_qzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1) (H b l : PTm 1)

def FamilyNetwork.maskedRetained : PTm 2 :=
  let z := var 1
  let value := liftedProduct (a.scanRetained H) (inst1 a.p z) (inst1 a.degree z) (inst1 a.S z)
    (inst1 H z) (inst1 a.Q z) (pairT (var 0) z)
  let out := liftMul (inst1 a.p z) (inst1 a.degree z) (inst1 a.S z) (inst1 H z)
    (inst1 (a.commonFactor H b) z) value
  let bad := firstRejected (inst1 a.Q z) (inst1 a.fullBase z) (inst1 a.records z) (var 0)
  sel (eqb bad (inst1 a.Q z)) (visibleNat (entry out (inst1 l z))) qzero

theorem FamilyNetwork.masked_retained_at (v : PTm 1) :
    inst2 (a.maskedRetained H b l) v (var 0) =
      sel (eqb (firstRejected a.Q a.fullBase a.records v) a.Q)
        (visibleNat (entry (liftMul a.p a.degree a.S H (a.commonFactor H b)
          (liftedProduct (a.scanRetained H) a.p a.degree a.S H a.Q (pairT v (var 0)))) l)) qzero := by
  simp only [maskedRetained,inst2,sel,subst_firstRejected,subst_visibleNat,subst_entry,subst_liftMul,
    subst_liftedProduct,subst_pairT,subst_inst1,subst_qzero,slot_inst,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_add,PTm.subst_mul,one,subst_eqb,
    PTm.subst_monus,PTm.subst_succ,PTm.subst_zero]

theorem FamilyNetwork.masked_retained_good (v : PTm 1) (fit : a.fullFits v ∈ theory M x) :
    (inst2 (a.maskedRetained H b l) v (var 0) ≐ visibleNat (entry
      (liftMul a.p a.degree a.S H (a.commonFactor H b) (a.retainedProduct H v)) l)) ∈ theory M x := by
  rw [a.masked_retained_at]
  have use := prepend fit (by simp [Uses] : Uses (theory M x) [])
  apply close (maximal M x) use
  refine (sel_one (eqb_of_eq (first_rejected_end _ _ _ _ (item use 0)))).eqTrans ?_
  ipra_rw [a.scan_retained_eq H v] using [subst_liftMul,subst_visibleNat,subst_entry]

theorem FamilyNetwork.masked_retained_bad (v : PTm 1) (bad : a.fullFits v ∉ theory M x) :
    (inst2 (a.maskedRetained H b l) v (var 0) ≐ qzero) ∈ theory M x := by
  rw [a.masked_retained_at]
  have h : neg (retainedFits a.Q a.fullBase a.records v) ∈ theory M x := bad
  have use := prepend h (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) use (sel_zero (eqb_of_ne (first_rejected_ne _ _ _ _ (item use 0))))

#print axioms FamilyNetwork.masked_retained_at
#print axioms FamilyNetwork.masked_retained_good
#print axioms FamilyNetwork.masked_retained_bad

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
