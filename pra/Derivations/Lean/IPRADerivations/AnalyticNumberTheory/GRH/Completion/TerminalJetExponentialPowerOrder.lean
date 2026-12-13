import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialOrder
import IPRADerivations.Foundations.BoundedSyntax

/-! If A has no terms below degree u, the polynomial returned by
the K-th power program has no terms below K*u. This also holds for
u larger than the input degree and at the zeroth power. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bounded_reflection)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalPolynomialPowers (powerPrefix prefix_succ subst_powerPrefix power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def orderSyntax : BFm 3 :=
  .all (var 1) (.imp (.eq (monus (succ (var 0)) (var 3)) zero)
    (.eq (entry (var 1) (var 0)) scalarZero))

def orderBit (A N u : PTm n) := bit orderSyntax ![A,N,u]

@[simp] theorem subst_orderBit {l : ℕ} (σ : Fin n → PTm l) (A N u : PTm n) :
    Syn.subst σ (orderBit A N u) = orderBit (Syn.subst σ A) (Syn.subst σ N) (Syn.subst σ u) := by
  simp only [orderBit,bit_subst]
  congr 1
  ext i
  fin_cases i <;> rfl

theorem order_test (A N u : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (orderBit A N u ≐ one) (starts A N u) := by
  have third : Syn.up ![A,N,u] 3 = Syn.shift u := rfl
  simpa only [third,orderBit,orderSyntax,starts,lt,le,formula,Fm.subst_all,
    Fm.subst_imp,Fm.subst_eq,subst_ap2,PTm.subst_monus,subst_entry,subst_scalarZero,
    Syn.subst_var,Syn.shift_var,PTm.subst_zero,PTm.subst_succ,Syn.up_zero,Syn.up_succ,Syn.up_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Fin.succ_zero_eq_one] using bounded_reflection (Γ := Γ) orderSyntax ![A,N,u]

theorem starts_zero (A N : PTm n) : Γ ⊢[PRAAx] starts A N zero := by
  unfold starts
  ipra_enter [_hi,hu]
  exact lt_zero_absurd _ hu

theorem starts_one (A N : PTm n) (h : Γ ⊢[PRAAx] entry A zero ≐ scalarZero) :
    Γ ⊢[PRAAx] starts A N one := by
  unfold starts
  ipra_enter [_hi,hu] with [h] using [subst_entry,subst_scalarZero]
  exact (entry_congr (.eqRefl _) (le_antisymm (Common.le_of_lt_succ hu) (zero_le _))).eqTrans h

private theorem next_order (A N u K j : PTm n) (ha : Γ ⊢[PRAAx] starts A (succ N) u)
    (hj : Γ ⊢[PRAAx] lt j K)
    (ih : Γ ⊢[PRAAx] starts (powerPrefix A N K j) (succ (j*N)) (j*u)) :
    Γ ⊢[PRAAx] starts (powerPrefix A N K (succ j)) (succ (succ j*N)) (succ j*u) := by
  ipra_rw [prefix_succ A N K j hj,succ_mul j N,succ_mul j u] using [subst_starts]
  exact product_starts _ _ _ _ _ _ ih ha

theorem prefix_starts (A N u K j : PTm n) (ha : Γ ⊢[PRAAx] starts A (succ N) u)
    (hj : Γ ⊢[PRAAx] le j K) :
    Γ ⊢[PRAAx] starts (powerPrefix A N K j) (succ (j*N)) (j*u) := by
  refine (order_test _ _ _).iffMp ?_
  ipra_induct_upto j using [subst_powerPrefix,subst_orderBit]
  · apply (order_test _ _ _).iffMpr
    ipra_rw [zero_mul u] using [subst_starts]
    exact starts_zero _ _
  · ipra_step [ih,hi] with [ha,hj] using [subst_starts,subst_powerPrefix,subst_orderBit]
    exact (order_test _ _ _).iffMpr (next_order _ _ _ _ _ ha (le_trans hi hj)
      ((order_test _ _ _).iffMp ih))

theorem power_starts (A N u K : PTm n) (ha : Γ ⊢[PRAAx] starts A (succ N) u) :
    Γ ⊢[PRAAx] starts (power A N K) (succ (K*N)) (K*u) :=
  prefix_starts _ _ _ _ _ ha (le_refl _)

#print axioms order_test
#print axioms starts_one
#print axioms power_starts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential
