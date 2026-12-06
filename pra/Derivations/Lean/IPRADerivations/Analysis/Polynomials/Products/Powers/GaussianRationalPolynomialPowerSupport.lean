import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalLowCoefficientConvolution
import IPRADerivations.Analysis.Logarithm.FiniteSeries.Composition.GaussianFiniteLogarithmPolynomial
import IPRADerivations.Foundations.BoundedSyntaxInduction
import IPRADerivations.Core.BinderTactics

/-!
# Actual low-exponent support of the existing polynomial powers

For an ORIGINAL zero constant coefficient, the SAME constructed j-th
power has zero coefficients at exponents e<j in the required range e<=N.
The existing bounded convolution and a genuine compiled bounded induction
prove this for numerical power caps/indices. No power-support or evaluator
law is supplied. The source H_d specialization derives its zero constant.
Full Bell identification and the analytic C4 tail remain separate.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalPolynomialPowerSupport

open_ipra
open GaussianRationalHorner (qzero qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalPolynomialPowers (powerPrefix prefix_succ)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_inside cauchySum term termBody term_at data)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lowSupport (C N K j : PTm n) : Fm PTm n := .all
  (lt (var 0) (succ (Syn.shift N)) ⟶ lt (var 0) (Syn.shift j) ⟶
    exponentCoefficient (powerPrefix (Syn.shift C) (Syn.shift N) (Syn.shift K) (Syn.shift j))
      (Syn.shift j*Syn.shift N) (var 0) ≐ qzero)
def supportLaw (C N K j : PTm n) : Fm PTm n := le j K ⟶ lowSupport C N K j
def supportSyntax (C N K j : PTm n) : BFm n := .imp (.le j K) (.all (succ N)
  (.imp (.lt (var 0) (Syn.shift j)) (.eq
    (exponentCoefficient (powerPrefix (Syn.shift C) (Syn.shift N) (Syn.shift K) (Syn.shift j))
      (Syn.shift j*Syn.shift N) (var 0)) qzero)))
ipra_subst lowSupport [Syn.subst_shift, Syn.shift_subst]
ipra_subst supportLaw
theorem support_formula (C N K j : PTm n) : formula (supportSyntax C N K j) = supportLaw C N K j := by
  simp [supportSyntax,supportLaw,lowSupport,formula,BFm.le,BFm.lt,le,lt]

theorem support_at (C N K j e : PTm n) (h : Γ ⊢[PRAAx] lowSupport C N K j)
    (he : Γ ⊢[PRAAx] le e N) (hj : Γ ⊢[PRAAx] lt e j) : Γ ⊢[PRAAx]
    exponentCoefficient (powerPrefix C N K j) (j*N) e ≐ qzero := by
  ipra_elim h at e with [Order.lt_succ_of_le he, hj] using [lowSupport]

theorem min_product (e j N : PTm n) (hN : Γ ⊢[PRAAx] le e N)
    (hj : Γ ⊢[PRAAx] le e j) : Γ ⊢[PRAAx] le e (j*N) := by
  refine .orE (zero_or_succ N) ?_ ?_
  · exact le_congr (.eqRefl _) ((congrMul (.eqRefl j) Prf.hyp0).eqTrans (mul_zero j)).eqSymm
      (le_congr (.eqRefl _) Prf.hyp0 hN.wk)
  · have hp : ((N ≐ succ (PTm.pred N)) :: Γ) ⊢[PRAAx] le one N :=
      Order.zero_lt_of_eq_succ Prf.hyp0
    exact le_trans hj.wk (le_congr (one_mul j) (mul_comm N j) (mul_le_mul_right j hp))

theorem cauchy_term_zero (C N K j e i : PTm n) (hC : Γ ⊢[PRAAx] entry C N ≐ qzero)
    (hSupport : Γ ⊢[PRAAx] lowSupport C N K j) (he : Γ ⊢[PRAAx] le e N)
    (hej : Γ ⊢[PRAAx] le e j) (hi : Γ ⊢[PRAAx] le i e) : Γ ⊢[PRAAx]
    term (powerPrefix C N K j) C (j*N) N e i ≐ qzero := by
  refine .orE (lt_or_eq_of_le hi) ?_ ?_
  · have hiz := support_at C N K j i hSupport.wk (le_trans (le_of_lt Prf.hyp0) he.wk)
      (lt_of_lt_of_le Prf.hyp0 hej.wk)
    have hip : (lt i e :: Γ) ⊢[PRAAx] le i (j*N) :=
      le_trans (le_of_lt Prf.hyp0) (min_product e j N he.wk hej.wk)
    have hEntry := (exponent_inside (powerPrefix C N K j) (j*N) i hip).eqSymm.eqTrans hiz
    exact (qmul_congr hEntry (.eqRefl _)).eqTrans (qmul_zero_left _)
  · have hidx : ((i ≐ e) :: Γ) ⊢[PRAAx] monus N (monus e i) ≐ N :=
      (congrMonus (.eqRefl _) ((congrMonus (.eqRefl _) Prf.hyp0).eqTrans (monus_self e))).eqTrans (monus_zero N)
    exact (qmul_congr (.eqRefl _) ((entry_congr (.eqRefl _) hidx).eqTrans hC.wk)).eqTrans (qmul_zero_right _)

theorem cauchy_zero (C N K j e : PTm n) (hC : Γ ⊢[PRAAx] entry C N ≐ qzero)
    (hSupport : Γ ⊢[PRAAx] lowSupport C N K j) (he : Γ ⊢[PRAAx] le e N)
    (hej : Γ ⊢[PRAAx] le e j) : Γ ⊢[PRAAx] cauchySum (powerPrefix C N K j) C (j*N) N e ≐ qzero := by
  refine GaussianRationalMatrixFiniteSums.sum_zero_of_terms termBody (succ e) (data (powerPrefix C N K j) C (j*N) N e) ?_
  unfold GaussianRationalMatrixFiniteSums.zeroTerms
  ipra_enter [hi] with [hC, hSupport, he, hej]
  exact (term_at _ _ _ _ _ (var 0)).eqTrans (cauchy_term_zero _ _ _ _ _ (var 0) hC hSupport he hej (Order.le_of_lt_succ hi))

theorem successor_zero (C N K j e : PTm n) (hC : Γ ⊢[PRAAx] entry C N ≐ qzero)
    (hSupport : Γ ⊢[PRAAx] lowSupport C N K j) (he : Γ ⊢[PRAAx] le e N)
    (hej : Γ ⊢[PRAAx] lt e (succ j)) (hj : Γ ⊢[PRAAx] lt j K) : Γ ⊢[PRAAx]
    exponentCoefficient (powerPrefix C N K (succ j)) (succ j*N) e ≐ qzero := by
  have ej : Γ ⊢[PRAAx] le e j := (succ_monus_succ _ _).eqSymm.eqTrans hej
  have hp := min_product e j N he ej
  have hnext := le_trans hp (mul_le_mul_right N (le_succ_self j))
  have hEntry : Γ ⊢[PRAAx] entry (powerPrefix C N K (succ j)) (monus (succ j*N) e) ≐
      entry (GaussianRationalPolynomialProduct.product (powerPrefix C N K j) C (j*N) N) (monus (j*N+N) e) :=
    entry_congr (prefix_succ C N K j hj) (congrMonus (by ipra_ring) (.eqRefl _))
  exact (exponent_inside _ _ _ hnext).eqTrans (hEntry.eqTrans
    ((GaussianRationalLowCoefficientConvolution.coefficient_cauchy (powerPrefix C N K j) C (j*N) N e hp he).eqTrans
      (cauchy_zero C N K j e hC hSupport he ej)))

theorem support_zero (C N K : PTm n) : Γ ⊢[PRAAx] supportLaw C N K zero := by
  refine .impI ?_
  unfold lowSupport
  ipra_enter [_he, hlt]
  exact lt_zero_absurd _ hlt

theorem low_support_step (C N K j : PTm n) (hC : Γ ⊢[PRAAx] entry C N ≐ qzero)
    (hs : Γ ⊢[PRAAx] lowSupport C N K j) (hj : Γ ⊢[PRAAx] lt j K) : Γ ⊢[PRAAx] lowSupport C N K (succ j) := by
  unfold lowSupport
  ipra_enter [he, hej] with [hC, hs, hj]
  exact successor_zero _ _ _ _ (var 0) hC hs (Order.le_of_lt_succ he) hej hj

theorem support_step (C N K j : PTm n) (hC : Γ ⊢[PRAAx] entry C N ≐ qzero)
    (ih : Γ ⊢[PRAAx] supportLaw C N K j) : Γ ⊢[PRAAx] supportLaw C N K (succ j) := by
  refine .impI ?_
  have hj : (le (succ j) K :: Γ) ⊢[PRAAx] le j K := le_trans (le_succ_self j) Prf.hyp0
  exact low_support_step C N K j hC.wk (.impE ih.wk hj) Prf.hyp0

theorem power_support (C N K j : PTm n) (hC : Γ ⊢[PRAAx] entry C N ≐ qzero)
    (hj : Γ ⊢[PRAAx] le j K) : Γ ⊢[PRAAx] lowSupport C N K j := by
  have all : Γ ⊢[PRAAx] .all (formula (supportSyntax (Syn.shift C) (Syn.shift N) (Syn.shift K) (var 0))) := by
    refine Foundations.BoundedSyntaxInduction.induction _ ?_ ?_
    · simpa only [support_formula,subst_supportLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using support_zero (Γ := Γ) C N K
    · simp only [support_formula,subst_supportLaw,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hC]
      exact support_step _ _ _ (var 0) hC ih
  ipra_elim all at j with [hj] using [support_formula, supportLaw]

theorem low_power_zero (C N K j e : PTm n) (hC : Γ ⊢[PRAAx] entry C N ≐ qzero)
    (hj : Γ ⊢[PRAAx] le j K) (he : Γ ⊢[PRAAx] le e N) (hej : Γ ⊢[PRAAx] lt e j) : Γ ⊢[PRAAx]
    exponentCoefficient (powerPrefix C N K j) (j*N) e ≐ qzero :=
  support_at C N K j e (power_support C N K j hC hj) he hej

theorem logarithm_power_zero (d K j e : PTm n) (hj : Γ ⊢[PRAAx] le j K)
    (he : Γ ⊢[PRAAx] le e d) (hej : Γ ⊢[PRAAx] lt e j) : Γ ⊢[PRAAx]
    exponentCoefficient (powerPrefix (GaussianFiniteLogarithmPolynomial.polynomial d) d K j) (j*d) e ≐ qzero :=
  low_power_zero _ _ _ _ _ (GaussianFiniteLogarithmPolynomial.polynomial_constant d) hj he hej

def output (C N K j e : PTm n) : PTm n :=
  pairT (powerPrefix C N K j) (exponentCoefficient (powerPrefix C N K j) (j*N) e)
def outputF : PR 5 := PTm.toPR (output (var 0) (var 1) (var 2) (var 3) (var 4))
def run (C N K j e : PTm n) : PTm n := PTm.app outputF ![C,N,K,j,e]
ipra_subst output
ipra_subst run

theorem program_at (C N K j e : PTm n) : Γ ⊢[PRAAx] run C N K j e ≐ output C N K j e := by
  simpa [run,outputF] using toPR_eq (Γ := Γ) (output (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) ![C,N,K,j,e]
theorem returned_power (C N K j e : PTm n) : Γ ⊢[PRAAx] fstT (run C N K j e) ≐ powerPrefix C N K j :=
  (program_at C N K j e).fstE
theorem returned_coefficient (C N K j e : PTm n) : Γ ⊢[PRAAx]
    sndT (run C N K j e) ≐ exponentCoefficient (powerPrefix C N K j) (j*N) e :=
  (program_at C N K j e).sndE
theorem returned_zero (C N K j e : PTm n) (hC : Γ ⊢[PRAAx] entry C N ≐ qzero)
    (hj : Γ ⊢[PRAAx] le j K) (he : Γ ⊢[PRAAx] le e N) (hej : Γ ⊢[PRAAx] lt e j) : Γ ⊢[PRAAx]
    sndT (run C N K j e) ≐ qzero :=
  (returned_coefficient C N K j e).eqTrans (low_power_zero C N K j e hC hj he hej)

theorem actual_power_low_support_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (entry (var 0) (var 1) ≐ qzero ⟶ le (var 3) (var 2) ⟶ lowSupport (var 0) (var 1) (var 2) (var 3)) :=
  closeUniv 4 (.impI (.impI (power_support _ _ _ _ Prf.hyp1 Prf.hyp0)))
theorem actual_low_power_coefficient_zero_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (entry (var 0) (var 1) ≐ qzero ⟶ le (var 3) (var 2) ⟶ le (var 4) (var 1) ⟶ lt (var 4) (var 3) ⟶
      exponentCoefficient (powerPrefix (var 0) (var 1) (var 2) (var 3)) (var 3*var 1) (var 4) ≐ qzero) :=
  closeUniv 5 (.impI (.impI (.impI (.impI (low_power_zero _ _ _ _ _ Prf.hyp0.wk.wk.wk hyp2 Prf.hyp1 Prf.hyp0)))))
theorem original_logarithm_power_support_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (le (var 2) (var 1) ⟶ le (var 3) (var 0) ⟶ lt (var 3) (var 2) ⟶
      exponentCoefficient (powerPrefix (GaussianFiniteLogarithmPolynomial.polynomial (var 0)) (var 0) (var 1) (var 2))
        (var 2*var 0) (var 3) ≐ qzero) :=
  closeUniv 4 (.impI (.impI (.impI (logarithm_power_zero _ _ _ _ hyp2 Prf.hyp1 Prf.hyp0))))
theorem actual_power_support_program_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (run (var 0) (var 1) (var 2) (var 3) (var 4) ≐ output (var 0) (var 1) (var 2) (var 3) (var 4)) :=
  closeUniv 5 (program_at _ _ _ _ _)
theorem actual_returned_low_power_zero_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (entry (var 0) (var 1) ≐ qzero ⟶ le (var 3) (var 2) ⟶ le (var 4) (var 1) ⟶ lt (var 4) (var 3) ⟶
      sndT (run (var 0) (var 1) (var 2) (var 3) (var 4)) ≐ qzero) :=
  closeUniv 5 (.impI (.impI (.impI (.impI (returned_zero _ _ _ _ _ Prf.hyp0.wk.wk.wk hyp2 Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.GaussianRationalPolynomialPowerSupport
