import IPRADerivations.Algebra.FiniteSeries.ExponentialOrder
import IPRADerivations.Algebra.FiniteSeries.FactorActions
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.TotalOrder
import IPRADerivations.Algebra.FiniteSeries.Binomial
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ExponentialWeightShift

/-! Multiply two exponential sums cleared by twice the order.

The binomial formula compares each Cauchy diagonal. Past the last
retained order the vanishing of the arguments removes the remaining
terms of the product of the two sums. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
open LeanProofs.IPRA.Analysis.ExponentialScalar (weight_product subst_weight)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

theorem jet_piece_product (p k F R S X N A B m i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (e : Γ ⊢[PRAAx] m ≐ i+j) :
    let q := pw p k
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] jetPiece p k F R S X (m+m) N m (jetScale q F N (binom m i) (mul A B)) ≐
      mul (jetPiece p k F R S X (i+i) N i A) (jetPiece p k F R S X (j+j) N j B) := by
  intro q mul
  have pos := le_trans Common.one_le_two hq
  ipra_rw [e] using [subst_jetPiece,subst_jetScale,binom,bden,fact]
  refine (jet_scale_congr _ _ _ (.eqRefl _) (jet_act_scale _ _ _ _ _ _ _ _ pos hF)).eqTrans ?_
  have powers : Γ ⊢[PRAAx] coeffPower q F R S X ((p+one)*(i+j)) ≐
      coeffMul q F R S (coeffPower q F R S X ((p+one)*i)) (coeffPower q F R S X ((p+one)*j)) := by
    ipra_rw [mul_add (p+one) i j] using [subst_coeffPower]
    exact coeff_power_add _ _ _ _ _ _ _ hq hF hR
  have separate := (jet_act_congr q F R S N powers (.eqRefl (mul A B))).eqTrans
    (jet_factor_action _ _ _ _ _ _ _ _ _ hq hF hR)
  refine (jet_scale_congr _ _ _ (.eqRefl _) (jet_scale_congr _ _ _ (.eqRefl _) separate)).eqTrans ?_
  exact jet_factor_scale _ _ _ _ _ _ _ _ _ _ _ pos hF (weight_product p k i j hp)

theorem jet_main_product (p k F R S X N A B m i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hi : Γ ⊢[PRAAx] le i m) :
    let q := pw p k
    let j := monus m i
    Γ ⊢[PRAAx] jetPiece p k F R S X (m+m) N m (jetCell q F R S N A B m i) ≐
      jetMul q F R S N (jetMainTerm p k F R S X (i+i) N A i)
        (jetMainTerm p k F R S X (j+j) N B j) :=
  jet_piece_product p k F R S X N _ _ m i (monus m i) hp hq hF hR (eq_add_of_le hi)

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
  ipra_enter [hi] with [hp,hq,hF,hR] using [subst_prime,subst_coeffPower,subst_weight,subst_tripleData,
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

#print axioms jet_piece_product
#print axioms jet_main_product
#print axioms order_exp_row
#print axioms order_exp_product

end LeanProofs.IPRA.Algebra.FiniteSeries
