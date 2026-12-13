import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffProduct

/-! At each prefix the program for W times the heterogeneous coupling
powers vanishes below the sum of the factor degrees. The induction
uses the reflected bounded order predicate. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalPolynomialPowers (power subst_power)
open RationalPolynomialProductGaussianEmbedding (product subst_product)
open TerminalJetExponential (starts subst_starts starts_zero product_starts power_starts
  orderBit subst_orderBit order_test)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def couplingInputs (p N A E m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ starts (entry (Syn.shift A) (var 0))
    (succ (Syn.shift N)) (pw (Syn.shift p) (entry (Syn.shift E) (var 0)) + one))
ipra_subst couplingInputs [Syn.subst_shift,Syn.shift_subst]

theorem coupling_power_starts (p N A e j : PTm n)
    (ha : Γ ⊢[PRAAx] starts A (succ N) (pw p e + one)) :
    Γ ⊢[PRAAx] starts (power A N (pw p j)) (succ (pw p j*N)) (couplingDegree p e j) := by
  unfold couplingDegree
  ipra_rw [mul_comm (pw p e + one) (pw p j)] using [subst_starts]
  exact power_starts _ _ _ _ ha

private theorem next_coupling_order (p N W A E J i : PTm n)
    (ha : Γ ⊢[PRAAx] starts (entry A i) (succ N) (pw p (entry E i) + one))
    (ih : Γ ⊢[PRAAx] starts (couplingProduct p N W A J i)
      (succ (couplingCap p N J i)) (couplingTotal p E J i)) :
    Γ ⊢[PRAAx] starts (couplingProduct p N W A J (succ i))
      (succ (couplingCap p N J (succ i))) (couplingTotal p E J (succ i)) := by
  ipra_rw [coupling_product_succ,coupling_cap_succ,coupling_total_succ] using [subst_starts]
  exact product_starts _ _ _ _ _ _ ih (coupling_power_starts _ _ _ _ _ ha)

theorem coupling_product_starts (p N W A E J m : PTm n)
    (ha : Γ ⊢[PRAAx] couplingInputs p N A E m) :
    Γ ⊢[PRAAx] starts (couplingProduct p N W A J m)
      (succ (couplingCap p N J m)) (couplingTotal p E J m) := by
  refine (order_test _ _ _).iffMp ?_
  ipra_induct_upto m using [subst_couplingProduct,subst_couplingCap,subst_couplingTotal,subst_orderBit]
  · apply (order_test _ _ _).iffMpr
    unfold couplingTotal
    ipra_rw [sum_zero] using [subst_starts]
    exact starts_zero _ _
  · ipra_step [ih,hi] using [subst_couplingProduct,subst_couplingCap,subst_couplingTotal,subst_orderBit]
    have h := ha.allOpen.wk.wk.impE hi
    exact (order_test _ _ _).iffMpr (next_coupling_order _ _ _ _ _ _ _ h
      ((order_test _ _ _).iffMp ih))

#print axioms coupling_power_starts
#print axioms coupling_product_starts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
