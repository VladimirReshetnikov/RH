import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetTotal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMainProduct

/-! Multiply two exponential sums cleared by twice the order.

The binomial formula compares each Cauchy diagonal. Past the last
retained order the vanishing of the arguments removes the remaining
terms of the product of the two sums. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem order_exp_row (p k F R S X N A B m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    let x := jetMainData p k F R S X zero N A
    let y := jetMainData p k F R S X zero N B
    Γ ⊢[PRAAx] jetMainTerm p k F R S X (m+m) N (jetAdd q F N A B) m ≐
      jetCauchy orderExpBody orderExpBody q F R S N x y m := by
  dsimp only [jetMainTerm]
  refine (jet_piece_congr _ _ _ _ _ _ _ _ (.eqRefl _) (jet_binomial _ _ _ _ _ _ _ _ hq hF hR)).eqTrans ?_
  refine jet_sum_action _ _ _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [hi] with [hp,hq,hF,hR] using [subst_prime,subst_monicPower,subst_weight,subst_tripleData,
    subst_jetCrossData,subst_jetMainData,pw]
  ipra_scope i sh Δ shifting [p,k,F,R,S,X,N,A,B,m]
  refine (jet_piece_congr _ _ _ _ _ _ _ _ (.eqRefl _) (jet_row_body _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (jet_main_product p' k' F' R' S' X' N' A' B' m' i hp hq hF hR
    (Common.le_of_lt_succ hi)).eqTrans ?_
  exact ((jet_cross_at _ _ _ _ _ _ _ _ _ _ _).eqTrans
    (jet_mul_congr _ _ _ _ _ (order_exp_at _ _ _ _ _ _ _ _ _)
      (order_exp_at _ _ _ _ _ _ _ _ _))).eqSymm

theorem order_exp_product (p k F R S X N A B a m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F N A a)
    (hB : Γ ⊢[PRAAx] jetVanish (pw p k) F N B a)
    (hN : Γ ⊢[PRAAx] le N (a * succ m)) :
    let q := pw p k
    let exp := fun Z => orderExp p k F R S X N Z m
    Γ ⊢[PRAAx] exp (jetAdd q F N A B) ≐ jetMul q F R S N (exp A) (exp B) := by
  have pos := le_trans Common.one_le_two hq
  refine Prf.eqTrans ?_ (jet_triangle_product _ _ _ _ _ _ _ _ _ _ _ pos hF hN
    (order_exp_graded _ _ _ _ _ _ _ _ _ _ hA) (order_exp_graded _ _ _ _ _ _ _ _ _ _ hB))
  refine jet_triangle_sum _ _ _ _ _ _ _ _ _ _ _ _ pos ?_
  unfold jetRowsThrough
  ipra_enter [_hi] with [hp,hq,hF,hR] using [subst_prime,subst_jetMainData,subst_jetAdd,pw]
  exact (order_exp_at _ _ _ _ _ _ _ _ _).eqTrans (order_exp_row _ _ _ _ _ _ _ _ _ _ hp hq hF hR)

#print axioms order_exp_row
#print axioms order_exp_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
