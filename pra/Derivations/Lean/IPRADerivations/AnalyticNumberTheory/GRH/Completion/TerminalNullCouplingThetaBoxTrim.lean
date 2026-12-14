import IPRADerivations.Foundations.BlockedSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetReadModels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTag

/-! Extend a coefficient sum to its allocated box when each unused slot
vanishes. The length bound also covers the empty word over an empty alphabet. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.BlockedSum (sum_trim)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend)

variable {M : PRAModel} {u : M.V}

theorem model_sum_trim (gen : Generated M u) (f : PTm 2) (q x K N : PTm 1) {R : PTm 1}
    (h : le K N ∈ theory M u)
    (tail : ∀ i : PTm 1, lt i N ∈ theory M u → le K i ∈ theory M u →
      (inst2 f i x ≐ zero) ∈ theory M u)
    (rows : (R ≐ rem (ap2 (sumF f) K x) q) ∈ theory M u) :
    (R ≐ rem (ap2 (sumF f) N x) q) ∈ theory M u := by
  have zeros : Fm.all (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift K) (var 0) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ zero) ∈ theory M u := by
    rw [all_iff gen]
    simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_le,subst_inst2,PTm.subst_zero,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    exact tail
  have nil : Uses (theory M u) [] := by simp [Uses]
  have ctx := prepend h (prepend zeros (prepend rows nil))
  exact close (maximal M u) ctx (Prf.hyp2.eqTrans
    (congrAp2 remF (sum_trim f x K N Prf.hyp0 Prf.hyp1).eqSymm (.eqRefl q)))

theorem model_half_bound (d : PTm 1) :
    le (succ (quo d two)) (succ d) ∈ theory M u :=
  close (maximal M u) (by simp [Uses] : Uses (theory M u) [])
    (Order.succ_le_succ (Division.quo_le_self Common.two_pos))

theorem model_span_bound (r d L : PTm 1) (hL : lt L (succ (quo d two)) ∈ theory M u) :
    le (pw r L) (span r d) ∈ theory M u := by
  have ctx := prepend hL (by simp [Uses] : Uses (theory M u) [])
  exact close (maximal M u) ctx (le_trans (pw_le_pw L (le_succ_self r))
    (pw_le_pw_exp (Common.one_le_succ r)
      (le_trans (Common.le_of_lt_succ Prf.hyp0) (Division.quo_le_self Common.two_pos))))

theorem model_fits_span (r d L E : PTm 1) (hL : lt L (succ (quo d two)) ∈ theory M u)
    (hE : lt E (pw r L) ∈ theory M u) : lt E (span r d) ∈ theory M u := by
  have bound := model_span_bound r d L hL
  have ctx := prepend hE (prepend bound (by simp [Uses] : Uses (theory M u) []))
  exact close (maximal M u) ctx (lt_of_lt_of_le Prf.hyp0 Prf.hyp1)

#print axioms model_sum_trim
#print axioms model_half_bound
#print axioms model_span_bound
#print axioms model_fits_span

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
