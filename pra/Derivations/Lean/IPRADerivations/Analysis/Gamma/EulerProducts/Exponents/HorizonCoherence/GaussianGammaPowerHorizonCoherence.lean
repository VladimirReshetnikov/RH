import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianPolynomialLowJetProduct
import IPRADerivations.Analysis.Polynomials.Products.LinearFactors.GaussianPolynomialLinearFactorCoefficients
import IPRADerivations.Analysis.Gamma.Taylor.ExponentCoefficients.GaussianGammaExponentCoefficientStability

/-!
# Original actual powers agree across Gamma coefficient horizons

The original power-prefix program retains its own true cap at each
successor. A genuine bounded-formula induction transports finite low
coefficient equality between buffers with different stored degrees.
The actual original Gamma input reader coherence discharges this input
relation, giving exact power-prefix coefficients across unrelated
degree horizons and ambient power caps. Only a finite comparison is
claimed here; regular all-degree coefficient names remain separate.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianGammaPowerHorizonCoherence

open_ipra
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalPolynomialPowers (powerPrefix)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_inside)
open GaussianRationalPolynomialExponentialStability (exponent_congr)
open GaussianPolynomialLowJetProduct (jetEqual jetSyntax jet_formula jet_at)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_transport {P N Q M P' N' Q' M' H : PTm n}
    (hP : Γ ⊢[PRAAx] P ≐ P') (hN : Γ ⊢[PRAAx] N ≐ N')
    (hQ : Γ ⊢[PRAAx] Q ≐ Q') (hM : Γ ⊢[PRAAx] M ≐ M')
    (h : Γ ⊢[PRAAx] jetEqual P N Q M H) : Γ ⊢[PRAAx] jetEqual P' N' Q' M' H := by
  unfold jetEqual
  ipra_enter [he0] with [hP, hN, hQ, hM, h]
  have he := Order.le_of_lt_succ he0
  exact (exponent_congr hP.eqSymm hN.eqSymm (.eqRefl (var 0))).eqTrans
    ((jet_at _ _ _ _ _ _ h he).eqTrans (exponent_congr hQ hM (.eqRefl _)))

theorem prefix_index (C N K : PTm n) {i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) : Γ ⊢[PRAAx]
    powerPrefix C N K i ≐ powerPrefix C N K j :=
  GaussianPolynomialDeterminantTerms.stage_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) h

theorem zero_power_jet (C N D M K T H : PTm n) : Γ ⊢[PRAAx]
    jetEqual (powerPrefix C N K zero) (zero*N) (powerPrefix D M T zero) (zero*M) H := by
  unfold jetEqual
  ipra_enter [_he]
  exact (exponent_congr (GaussianRationalPolynomialPowers.prefix_zero _ _ _) (zero_mul _) (.eqRefl (var 0))).eqTrans
    (exponent_congr (GaussianRationalPolynomialPowers.prefix_zero _ _ _) (zero_mul _) (.eqRefl (var 0))).eqSymm

theorem first_power_reader (C N K e : PTm n) (hK : Γ ⊢[PRAAx] lt zero K)
    (he : Γ ⊢[PRAAx] le e N) : Γ ⊢[PRAAx]
    exponentCoefficient (powerPrefix C N K one) (one*N) e ≐ qmul qone (exponentCoefficient C N e) := by
  have code := (GaussianRationalPolynomialPowers.prefix_succ (Γ := Γ) C N K zero hK).eqTrans
    (GaussianPolynomialDeterminantTerms.product_congr (GaussianRationalPolynomialPowers.prefix_zero C N K)
      (.eqRefl C) (zero_mul N) (.eqRefl N))
  exact (exponent_congr code (one_mul N) (.eqRefl e)).eqTrans
    ((exponent_inside _ _ _ he).eqTrans
      ((GaussianPolynomialLinearFactorCoefficients.constant_left_value _ _ _ _
        (GaussianRationalMonicReconstruction.monus_le_left N e)).eqTrans
          (qmul_congr (.eqRefl qone) (exponent_inside C N e he).eqSymm)))

def powerLaw (C N D M K T H r : PTm n) : Fm PTm n := lt r K ⟶ lt r T ⟶
  jetEqual (powerPrefix C N K (succ r)) (succ r*N) (powerPrefix D M T (succ r)) (succ r*M) H
def powerSyntax (C N D M K T H r : PTm n) : BFm n := .imp (.lt r K) (.imp (.lt r T)
  (jetSyntax (powerPrefix C N K (succ r)) (succ r*N) (powerPrefix D M T (succ r)) (succ r*M) H))
ipra_subst powerLaw
theorem power_formula (C N D M K T H r : PTm n) : formula (powerSyntax C N D M K T H r) = powerLaw C N D M K T H r := by
  simp [powerSyntax,powerLaw,formula,jet_formula,BFm.lt,BFm.le,lt,le]

theorem first_power_jet (C N D M K T H : PTm n) (h : Γ ⊢[PRAAx] jetEqual C N D M H)
    (hN : Γ ⊢[PRAAx] le H N) (hM : Γ ⊢[PRAAx] le H M)
    (hK : Γ ⊢[PRAAx] lt zero K) (hT : Γ ⊢[PRAAx] lt zero T) : Γ ⊢[PRAAx]
    jetEqual (powerPrefix C N K one) (one*N) (powerPrefix D M T one) (one*M) H := by
  unfold jetEqual
  ipra_enter [he0] with [h, hN, hM, hK, hT]
  have he := Order.le_of_lt_succ he0
  exact (first_power_reader _ _ _ (var 0) hK (le_trans he hN)).eqTrans
    ((qmul_congr (.eqRefl qone) (jet_at _ _ _ _ _ _ h he)).eqTrans
      (first_power_reader _ _ _ (var 0) hT (le_trans he hM)).eqSymm)

theorem positive_degree_bound (H N r : PTm n) (hN : Γ ⊢[PRAAx] le H N) : Γ ⊢[PRAAx] le H (succ r*N) :=
  le_trans hN (le_congr (one_mul N) (.eqRefl _) (mul_le_mul_right N (zero_lt_succ r)))

theorem power_base (C N D M K T H : PTm n) (h : Γ ⊢[PRAAx] jetEqual C N D M H)
    (hN : Γ ⊢[PRAAx] le H N) (hM : Γ ⊢[PRAAx] le H M) : Γ ⊢[PRAAx] powerLaw C N D M K T H zero :=
  .impI (.impI (first_power_jet _ _ _ _ _ _ _ h.wk.wk hN.wk.wk hM.wk.wk Prf.hyp1 Prf.hyp0))

theorem power_step (C N D M K T H r : PTm n) (h : Γ ⊢[PRAAx] jetEqual C N D M H)
    (hN : Γ ⊢[PRAAx] le H N) (hM : Γ ⊢[PRAAx] le H M)
    (ih : Γ ⊢[PRAAx] powerLaw C N D M K T H r) : Γ ⊢[PRAAx] powerLaw C N D M K T H (succ r) := by
  unfold powerLaw
  ipra_enter [hK, hT] with [h, hN, hM, ih]
  have previous := (ih.impE (lt_of_le_of_lt (le_succ_self r) hK)).impE (lt_of_le_of_lt (le_succ_self r) hT)
  have products := GaussianPolynomialLowJetProduct.product_jet
    (powerPrefix C N K (succ r)) (succ r*N) C N (powerPrefix D M T (succ r)) (succ r*M) D M H
    previous h (positive_degree_bound H N r hN) hN (positive_degree_bound H M r hM) hM
  exact jet_transport (GaussianRationalPolynomialPowers.prefix_succ C N K (succ r) hK).eqSymm
    (by ipra_ring) (GaussianRationalPolynomialPowers.prefix_succ D M T (succ r) hT).eqSymm (by ipra_ring) products

theorem positive_power_jet (C N D M K T H r : PTm n) (h : Γ ⊢[PRAAx] jetEqual C N D M H)
    (hN : Γ ⊢[PRAAx] le H N) (hM : Γ ⊢[PRAAx] le H M)
    (hK : Γ ⊢[PRAAx] lt r K) (hT : Γ ⊢[PRAAx] lt r T) : Γ ⊢[PRAAx]
    jetEqual (powerPrefix C N K (succ r)) (succ r*N) (powerPrefix D M T (succ r)) (succ r*M) H := by
  have all : Γ ⊢[PRAAx] .all (formula (powerSyntax (Syn.shift C) (Syn.shift N) (Syn.shift D) (Syn.shift M)
      (Syn.shift K) (Syn.shift T) (Syn.shift H) (var 0))) := by
    refine Foundations.BoundedSyntaxInduction.induction _ ?_ ?_
    · simpa only [power_formula,subst_powerLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using power_base C N D M K T H h hN hM
    · simp only [power_formula,subst_powerLaw,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [h, hN, hM] using [power_formula]
      exact power_step _ _ _ _ _ _ _ (var 0) h hN hM ih
  ipra_elim all at r with [hK, hT] using [power_formula, powerLaw]

theorem power_jet (C N D M K T H j : PTm n) (h : Γ ⊢[PRAAx] jetEqual C N D M H)
    (hN : Γ ⊢[PRAAx] le H N) (hM : Γ ⊢[PRAAx] le H M)
    (hK : Γ ⊢[PRAAx] le j K) (hT : Γ ⊢[PRAAx] le j T) : Γ ⊢[PRAAx]
    jetEqual (powerPrefix C N K j) (j*N) (powerPrefix D M T j) (j*M) H := by
  refine .orE (zero_or_succ j) ?_ ?_
  · exact jet_transport (prefix_index C N K Prf.hyp0.eqSymm) (congrMul Prf.hyp0.eqSymm (.eqRefl N))
      (prefix_index D M T Prf.hyp0.eqSymm) (congrMul Prf.hyp0.eqSymm (.eqRefl M)) (zero_power_jet _ _ _ _ _ _ _)
  · ipra_branch hj with [h, hN, hM, hK, hT]
    exact jet_transport (prefix_index C N K hj.eqSymm) (congrMul hj.eqSymm (.eqRefl N))
      (prefix_index D M T hj.eqSymm) (congrMul hj.eqSymm (.eqRefl M))
      (positive_power_jet _ _ _ _ _ _ _ _ h hN hM (le_congr hj (.eqRefl K) hK) (le_congr hj (.eqRefl T) hT))

theorem original_input_jet (q N L M H : PTm n)
    (hL : Γ ⊢[PRAAx] le H (GaussianGammaReciprocalDegreeCells.degree L))
    (hM : Γ ⊢[PRAAx] le H (GaussianGammaReciprocalDegreeCells.degree M)) : Γ ⊢[PRAAx]
    jetEqual (GaussianGammaExponentCoefficientPolynomial.polynomial q N L) (GaussianGammaReciprocalDegreeCells.degree L)
      (GaussianGammaExponentCoefficientPolynomial.polynomial q N M) (GaussianGammaReciprocalDegreeCells.degree M) H := by
  unfold jetEqual
  ipra_enter [he0] with [hL, hM]
  have he := Order.le_of_lt_succ he0
  exact GaussianGammaExponentCoefficientStability.input_horizon_coherence _ _ _ _ (var 0)
    (le_trans he hL) (le_trans he hM)

theorem original_positive_power_horizon (q N L M K T H r : PTm n)
    (hL : Γ ⊢[PRAAx] le H (GaussianGammaReciprocalDegreeCells.degree L))
    (hM : Γ ⊢[PRAAx] le H (GaussianGammaReciprocalDegreeCells.degree M))
    (hK : Γ ⊢[PRAAx] lt r K) (hT : Γ ⊢[PRAAx] lt r T) : Γ ⊢[PRAAx]
    jetEqual (powerPrefix (GaussianGammaExponentCoefficientPolynomial.polynomial q N L) (GaussianGammaReciprocalDegreeCells.degree L) K (succ r))
      (succ r*GaussianGammaReciprocalDegreeCells.degree L)
      (powerPrefix (GaussianGammaExponentCoefficientPolynomial.polynomial q N M) (GaussianGammaReciprocalDegreeCells.degree M) T (succ r))
      (succ r*GaussianGammaReciprocalDegreeCells.degree M) H :=
  positive_power_jet _ _ _ _ _ _ _ _ (original_input_jet q N L M H hL hM) hL hM hK hT

theorem original_power_horizon (q N L M K T H j : PTm n)
    (hL : Γ ⊢[PRAAx] le H (GaussianGammaReciprocalDegreeCells.degree L))
    (hM : Γ ⊢[PRAAx] le H (GaussianGammaReciprocalDegreeCells.degree M))
    (hK : Γ ⊢[PRAAx] le j K) (hT : Γ ⊢[PRAAx] le j T) : Γ ⊢[PRAAx]
    jetEqual (powerPrefix (GaussianGammaExponentCoefficientPolynomial.polynomial q N L) (GaussianGammaReciprocalDegreeCells.degree L) K j)
      (j*GaussianGammaReciprocalDegreeCells.degree L)
      (powerPrefix (GaussianGammaExponentCoefficientPolynomial.polynomial q N M) (GaussianGammaReciprocalDegreeCells.degree M) T j)
      (j*GaussianGammaReciprocalDegreeCells.degree M) H :=
  power_jet _ _ _ _ _ _ _ _ (original_input_jet q N L M H hL hM) hL hM hK hT

theorem original_Gamma_positive_power_horizon_coherence_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (le (var 6) (GaussianGammaReciprocalDegreeCells.degree (var 2)) ⟶
      le (var 6) (GaussianGammaReciprocalDegreeCells.degree (var 3)) ⟶ lt (var 7) (var 4) ⟶ lt (var 7) (var 5) ⟶
      jetEqual
        (powerPrefix (GaussianGammaExponentCoefficientPolynomial.polynomial (var 0) (var 1) (var 2)) (GaussianGammaReciprocalDegreeCells.degree (var 2)) (var 4) (succ (var 7)))
        (succ (var 7)*GaussianGammaReciprocalDegreeCells.degree (var 2))
        (powerPrefix (GaussianGammaExponentCoefficientPolynomial.polynomial (var 0) (var 1) (var 3)) (GaussianGammaReciprocalDegreeCells.degree (var 3)) (var 5) (succ (var 7)))
        (succ (var 7)*GaussianGammaReciprocalDegreeCells.degree (var 3)) (var 6)) :=
  closeUniv 8 (.impI (.impI (.impI (.impI
    (original_positive_power_horizon _ _ _ _ _ _ _ _ Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp1 Prf.hyp0)))))

theorem original_Gamma_power_horizon_coherence_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (le (var 6) (GaussianGammaReciprocalDegreeCells.degree (var 2)) ⟶
      le (var 6) (GaussianGammaReciprocalDegreeCells.degree (var 3)) ⟶ le (var 7) (var 4) ⟶ le (var 7) (var 5) ⟶
      jetEqual
        (powerPrefix (GaussianGammaExponentCoefficientPolynomial.polynomial (var 0) (var 1) (var 2)) (GaussianGammaReciprocalDegreeCells.degree (var 2)) (var 4) (var 7))
        (var 7*GaussianGammaReciprocalDegreeCells.degree (var 2))
        (powerPrefix (GaussianGammaExponentCoefficientPolynomial.polynomial (var 0) (var 1) (var 3)) (GaussianGammaReciprocalDegreeCells.degree (var 3)) (var 5) (var 7))
        (var 7*GaussianGammaReciprocalDegreeCells.degree (var 3)) (var 6)) :=
  closeUniv 8 (.impI (.impI (.impI (.impI
    (original_power_horizon _ _ _ _ _ _ _ _ Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.GaussianGammaPowerHorizonCoherence
