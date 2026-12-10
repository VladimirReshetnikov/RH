import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginStepTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.JoinNoGoOrder
import IPRADerivations.Analysis.Polynomials.Products.GaussianRationalPolynomialProductDerivative

/-!
# The margin step for the product of two tables

For two tables `P`, `Q` (lengths `N+1`, `M+1`) the product table
`GaussianRationalPolynomialProduct.product P Q N M` evaluates to `P(z)·Q(z)` and its derivative is
`P'(z)·Q(z) + P(z)·Q'(z)`. The margin step of `MarginStepTable` applied to the product table needs
only the PRODUCT of the two margins and the real part of the SUM of the two logarithmic
derivatives:

* `product_cap`: caps `|P(x+w)| ≤ A`, `|Q(x+w)| ≤ B` on a disk give the cap `A·B` of the product
  table on the same disk;
* `factor_lower`: `|a·b| ≥ m/D` and `|b| ≤ C/K` give `|a| ≥ m·K/(D·C)`: a margin of the product and
  a cap of one factor give a margin of the other;
* `product_log`: where `P(x)`, `Q(x)` and `P(x)·Q(x)` are invertible, the logarithmic derivative
  of the product table is the sum `P'(x)/P(x) + Q'(x)/Q(x)`;
* `product_margin_step`: with caps `M₁`, `M₂` of `P`, `Q` on `|w| ≤ 1/Dc` about a canonical `x`,
  `|h| ≤ A/E`, `2·Dc·A ≤ E`: if

      `|P(x)·Q(x)| ≥ m/D`   and   `Re (h·(P'(x)/P(x) + Q'(x)/Q(x))) ≤ Gn/Gd ≤ 1`,

  then

      `|P(x−h)·Q(x−h)| ≥ (m·(Gd − Gn)·E² − 8·Dc²·M₁·M₂·A²·D·Gd)/(D·Gd·E²)`.

No margin of the single tables is assumed: it follows from the margin of the product and the caps.
A product of more tables is a product table of product tables; the statement for a family indexed
by `o < n` (a bounded product) is not proved here.

Not proved here (explicit hypotheses): lengths, `1 ≤ N + M`, `x` canonical, the two caps, the
bound of the step, the margin of the product at `x`, the upper bound of the real part of the sum,
`Gn ≤ Gd`, positivity of the constants.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginStepProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RationalValueBounds (upper upper_congr)
open ComplexLogarithmRemainder (normSq)
open GaussianRationalHorner (canonical evaluate qzero qadd qmul qmul_represents)
open GaussianRationalMetric (qsub bounded bounded_to_cleared)
open GaussianRationalReciprocal (reciprocal qone bound_congr bounded_product)
open GaussianRationalL1 (rawDen rawGaussian raw_represents raw_den_positive)
open GaussianRationalLowerBounds (lower lower_congr lower_to_cleared lower_from_representation
  reciprocal_identity_of_lower)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRationalPolynomialProduct (product product_length product_evaluation subst_product)
open GaussianRationalPolynomialProductDerivative (product_derivative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qadd_zero_right)
open ChartDictionaryAffine (centreCap centre_cap_at subst_centreCap)
open JoinNoGoOrder (lower_zero)
open MarginStepTable (margin_step)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

local notation "deriv" => GaussianRationalHornerDerivative.evaluate

/-- **The cap of a product table.** -/
theorem product_cap (P Q N M x R S A B : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ M)
    (capP : Γ ⊢[PRAAx] centreCap P x R S A one) (capQ : Γ ⊢[PRAAx] centreCap Q x R S B one) :
    Γ ⊢[PRAAx] centreCap (product P Q N M) x R S (A*B) one := by
  unfold centreCap
  ipra_enter [hw] with [hP, hQ, capP, capQ] using [subst_length, subst_centreCap, subst_product]
  exact bound_congr (product_evaluation _ _ _ _ _ hP hQ).eqSymm (.eqRefl _) (one_mul one)
    (bounded_product _ _ _ _ _ _ (le_refl one) (le_refl one)
      (centre_cap_at _ _ _ _ _ _ _ capP hw) (centre_cap_at _ _ _ _ _ _ _ capQ hw))

/-- The value at the centre is bounded by the cap. -/
theorem centre_value (P x R S A : PTm n) (hx : Γ ⊢[PRAAx] canonical x)
    (hS : Γ ⊢[PRAAx] le one S) (cap : Γ ⊢[PRAAx] centreCap P x R S A one) :
    Γ ⊢[PRAAx] bounded (evaluate P x) A one :=
  bound_congr (evaluate_congr (.eqRefl P) (qadd_zero_right x hx)) (.eqRefl _) (.eqRefl _)
    (centre_cap_at P x R S A one qzero cap (GaussianMonicResidualRadius.zero_bounded R S hS))

/-- **A margin of a product and a cap of one factor give a margin of the other factor.** -/
theorem factor_lower (a b m D C K : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hC : Γ ⊢[PRAAx] le one C) (hK : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] lower (qmul a b) m D) (hb : Γ ⊢[PRAAx] bounded b C K) :
    Γ ⊢[PRAAx] lower a (m*K) (D*C) := by
  have hEa := raw_den_positive (Γ := Γ) a
  have hEb := raw_den_positive (Γ := Γ) b
  have c1 : Γ ⊢[PRAAx] le (m*m*((rawDen a*rawDen b)*(rawDen a*rawDen b)))
      (D*D*normSq (ComplexLogarithmRemainder.mul (rawGaussian a) (rawGaussian b))) :=
    lower_to_cleared (qmul a b) _ (rawDen a*rawDen b) m D (Common.one_le_mul _ _ hEa hEb) hD
      (qmul_represents a b _ _ _ _ hEa hEb (raw_represents a) (raw_represents b)) h
  have c2 : Γ ⊢[PRAAx] le ((K*K)*normSq (rawGaussian b)) ((C*C)*(rawDen b*rawDen b)) :=
    bounded_to_cleared b (rawGaussian b) (rawDen b) C K hEb hK (raw_represents b) hb
  have e := natEq (ComplexLogarithmRemainder.normSq_mul (Γ := Γ) (rawGaussian a) (rawGaussian b))
  refine lower_from_representation a (rawGaussian a) (rawDen a) (m*K) (D*C) hEa
    (Common.one_le_mul _ _ hD hC) (raw_represents a)
    (Common.mul_cancel_le (Common.one_le_mul _ _ hEb hEb) ?_)
  show Γ ⊢[PRAAx] le ((rawDen b*rawDen b)*((m*K)*(m*K)*(rawDen a*rawDen a)))
    ((rawDen b*rawDen b)*((D*C)*(D*C)*normSq (rawGaussian a)))
  ipra_le (𝔞 K * 𝔞 K) * sl c1 + (𝔞 D * 𝔞 D * 𝔞 (normSq (rawGaussian a))) * sl c2
    with (𝔞 K * 𝔞 K * 𝔞 D * 𝔞 D) * e

/-- **The logarithmic derivative of a product table is the sum of the logarithmic
derivatives**, where the values are invertible. -/
theorem product_log (P Q N M x : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ M)
    (uP : Γ ⊢[PRAAx] qmul (evaluate P x) (reciprocal (evaluate P x)) ≐ qone)
    (uQ : Γ ⊢[PRAAx] qmul (evaluate Q x) (reciprocal (evaluate Q x)) ≐ qone)
    (uPQ : Γ ⊢[PRAAx] qmul (evaluate (product P Q N M) x)
      (reciprocal (evaluate (product P Q N M) x)) ≐ qone) :
    Γ ⊢[PRAAx] quotient (deriv (product P Q N M) x) (evaluate (product P Q N M) x) ≐
      qadd (quotient (deriv P x) (evaluate P x)) (quotient (deriv Q x) (evaluate Q x)) := by
  have eV := product_evaluation P Q N M x hP hQ
  have eD := product_derivative P Q N M x hP hQ
  have u' : Γ ⊢[PRAAx] qmul (qmul (evaluate P x) (evaluate Q x))
      (reciprocal (evaluate (product P Q N M) x)) ≐ qone :=
    (qmul_congr eV.eqSymm (.eqRefl _)).eqTrans uPQ
  have key : Γ ⊢[PRAAx] qmul (qadd (qmul (deriv P x) (evaluate Q x)) (qmul (evaluate P x) (deriv Q x)))
      (reciprocal (evaluate (product P Q N M) x)) ≐
      qadd (qmul (deriv P x) (reciprocal (evaluate P x)))
        (qmul (deriv Q x) (reciprocal (evaluate Q x))) := by
    ipra_gauss_eq with [u', uP, uQ]
  exact (qmul_congr eD (.eqRefl _)).eqTrans key

/-- **The margin step for the product of two tables.** -/
theorem product_margin_step (P Q N M x h Dc A E M₁ M₂ m D Gn Gd : PTm n)
    (hP : Γ ⊢[PRAAx] length P ≐ succ N) (hQ : Γ ⊢[PRAAx] length Q ≐ succ M)
    (hd : Γ ⊢[PRAAx] le one (N+M)) (hx : Γ ⊢[PRAAx] canonical x)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hE : Γ ⊢[PRAAx] le one E) (hA : Γ ⊢[PRAAx] le one A)
    (hM₁ : Γ ⊢[PRAAx] le one M₁) (hM₂ : Γ ⊢[PRAAx] le one M₂)
    (hh : Γ ⊢[PRAAx] bounded h A E) (hhalf : Γ ⊢[PRAAx] le (two*(Dc*A)) E)
    (capP : Γ ⊢[PRAAx] centreCap P x one Dc M₁ one)
    (capQ : Γ ⊢[PRAAx] centreCap Q x one Dc M₂ one)
    (hD : Γ ⊢[PRAAx] le one D) (hGd : Γ ⊢[PRAAx] le one Gd) (hG : Γ ⊢[PRAAx] le Gn Gd)
    (low : Γ ⊢[PRAAx] lower (qmul (evaluate P x) (evaluate Q x)) m D)
    (logb : Γ ⊢[PRAAx] upper
      (fstT (qmul h (qadd (quotient (deriv P x) (evaluate P x))
        (quotient (deriv Q x) (evaluate Q x))))) (fstT (qzero : PTm n)) Gn Gd) :
    Γ ⊢[PRAAx] lower (qmul (evaluate P (qsub x h)) (evaluate Q (qsub x h)))
      (monus (m * monus Gd Gn * (E*E)) (num 8*(Dc*Dc*(M₁*M₂))*(A*A)*(D*Gd))) (D*Gd*(E*E)) := by
  have hDen : Γ ⊢[PRAAx] le one (D*Gd*(E*E)) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hD hGd) (Common.one_le_mul _ _ hE hE)
  refine .orE (zero_or_succ m) ?_ ?_
  · have h0 : ((m ≐ zero) :: Γ) ⊢[PRAAx] m ≐ zero := Prf.hyp0
    exact lower_congr (.eqRefl _)
      ((zero_monus _).eqSymm.eqTrans (congrMonus
        ((zero_mul _).eqSymm.eqTrans (congrMul
          ((zero_mul _).eqSymm.eqTrans (congrMul h0.eqSymm (.eqRefl _))) (.eqRefl _)))
        (.eqRefl _))) (.eqRefl _) (lower_zero _ _ hDen.wk)
  · have hm : ((m ≐ succ (pred m)) :: Γ) ⊢[PRAAx] le one m := Common.one_le_of_pos Prf.hyp0
    have hP' := hP.wk (ψ := m ≐ succ (pred m))
    have hQ' := hQ.wk (ψ := m ≐ succ (pred m))
    have hx' := hx.wk (ψ := m ≐ succ (pred m))
    have hDc' := hDc.wk (ψ := m ≐ succ (pred m))
    have hD' := hD.wk (ψ := m ≐ succ (pred m))
    have capP' := capP.wk (ψ := m ≐ succ (pred m))
    have capQ' := capQ.wk (ψ := m ≐ succ (pred m))
    have low' := low.wk (ψ := m ≐ succ (pred m))
    have lowP : ((m ≐ succ (pred m)) :: Γ) ⊢[PRAAx] lower (evaluate P x) (m*one) (D*M₂) :=
      factor_lower _ _ m D M₂ one hD' (hM₂.wk) (le_refl one) low'
        (centre_value Q x one Dc M₂ hx' hDc' capQ')
    have lowQ : ((m ≐ succ (pred m)) :: Γ) ⊢[PRAAx] lower (evaluate Q x) (m*one) (D*M₁) :=
      factor_lower _ _ m D M₁ one hD' (hM₁.wk) (le_refl one)
        (lower_congr (qmul_commutative _ _) (.eqRefl _) (.eqRefl _) low')
        (centre_value P x one Dc M₁ hx' hDc' capP')
    have hm1 : ((m ≐ succ (pred m)) :: Γ) ⊢[PRAAx] le one (m*one) :=
      Common.one_le_mul _ _ hm (le_refl one)
    have lowPQ : ((m ≐ succ (pred m)) :: Γ) ⊢[PRAAx]
        lower (evaluate (product P Q N M) x) m D :=
      lower_congr (product_evaluation P Q N M x hP' hQ').eqSymm (.eqRefl _) (.eqRefl _) low'
    have ident := product_log P Q N M x hP' hQ'
      (reciprocal_identity_of_lower _ (m*one) (D*M₂) hm1
        (Common.one_le_mul _ _ hD' hM₂.wk) lowP)
      (reciprocal_identity_of_lower _ (m*one) (D*M₁) hm1
        (Common.one_le_mul _ _ hD' hM₁.wk) lowQ)
      (reciprocal_identity_of_lower _ m D hm hD' lowPQ)
    have raw := margin_step (product P Q N M) (N+M) x h Dc A E (M₁*M₂) m D Gn Gd
      (product_length P Q N M) hd.wk hx' hDc' hE.wk hA.wk
      (Common.one_le_mul _ _ hM₁.wk hM₂.wk) hh.wk hhalf.wk
      (product_cap P Q N M x one Dc M₁ M₂ hP' hQ' capP' capQ') hD' hGd.wk hG.wk lowPQ
      (upper_congr (congrFst (qmul_congr (.eqRefl h) ident.eqSymm)) (.eqRefl _) (.eqRefl _)
        (.eqRefl _) logb.wk)
    exact lower_congr (product_evaluation P Q N M (qsub x h) hP' hQ') (.eqRefl _) (.eqRefl _) raw

#print axioms product_cap
#print axioms factor_lower
#print axioms product_log
#print axioms product_margin_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginStepProduct
