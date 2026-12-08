import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueMoveCells
import IPRADerivations.Analysis.Polynomials.Elimination.RowReduction.GaussianRationalRowElimination

/-!
# The raising and the lowering of one row: the diagonal cells of the commutator

Notation as in `SourceCoefficientReductionUniqueMoveCells`. For one row `a`, with
`α = dg b (pairT a k) d`, `β = dg b (pairT a (k + 1)) d` and `c = eqb Rc[a] τ`:

* `ef_diagonal`: if `Rc[a] = τ`, the cell `efCell … d a a` of `E (F Y)` is `(β + 1) · α · Y[d]`;
* `fe_diagonal`: if `Rc[a] = τ`, the cell `feCell … d a a` of `F (E Y)` is `(α + 1) · β · Y[d]`;
* `diagonal_cells`:

      efCell Y N b Rc τ k d a a + (c · β) · Y[d] ≐ feCell Y N b Rc τ k d a a + (c · α) · Y[d].

This is the contribution of the row `a` to the commutator `[E, F] = Σ_a (x_{a,k} ∂/∂x_{a,k} -
x_{a,k+1} ∂/∂x_{a,k+1})`, written without subtraction. The statements are for arbitrary terms in an
arbitrary context, at a positive radix, under the hypothesis that a nonzero coefficient of `Y` at
`d` implies that the digits of `d` at the labels `pairT a k` and `pairT a (k + 1)` are below
`b - 1`; in `diagonal_cells` this hypothesis is asked for a row of the colour `τ` only. Scalars are the Gaussian codes `signed p zero` of natural numbers.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueDiagonalCell

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qadd qmul canonical qmul_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision
  (qone qzero_canonical qadd_congr qmul_congr qmul_zero_left qmul_zero_right qzero_add)
open LeanProofs.IPRA.Analysis.GaussianReciprocalHorner (qmul_associative)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (distribute_right)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open SourceCoefficientReductionSemiEuler (digitScalar digit_congr eulerCoefficient euler_coefficient_congr)
open SourceCoefficientReductionSignedScalar
  (signed signed_congr_parts signed_zero signed_one signed_mul signed_add)
open SourceCoefficientReductionUniqueDigitMoves
open SourceCoefficientReductionUniqueLowering
open SourceCoefficientReductionUniqueMoveCells
  (shiftOf raiseTerm efCell feCell lowering_term_digit_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Scalars -/

/-- The product of the codes of two natural numbers is the code of the product. -/
theorem signed_prod (p p' : PTm n) : Γ ⊢[PRAAx] qmul (signed p zero) (signed p' zero) ≐ signed (p * p') zero :=
  (signed_mul p zero p' zero).eqTrans (signed_congr_parts (by ipra_ring) (by ipra_ring))

/-- `p · (p' · V) = (p p') · V`. -/
theorem scaled (p p' V : PTm n) :
    Γ ⊢[PRAAx] qmul (signed p zero) (qmul (signed p' zero) V) ≐ qmul (signed (p * p') zero) V :=
  (qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr (signed_prod p p') (.eqRefl V))

/-- `p · V + p' · V = (p + p') · V`. -/
theorem scaled_add (p p' V : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul (signed p zero) V) (qmul (signed p' zero) V) ≐ qmul (signed (p + p') zero) V :=
  (distribute_right _ _ _).eqSymm.eqTrans
    (qmul_congr ((signed_add p zero p' zero).eqTrans (signed_congr_parts (.eqRefl _) (add_zero zero))) (.eqRefl V))

private theorem one_left (X : PTm n) (hX : Γ ⊢[PRAAx] canonical X) : Γ ⊢[PRAAx] qmul qone X ≐ X :=
  (GaussianRationalFiniteProduct.raw_one_left X).eqTrans (GaussianTranslatedNonconstant.recode_eq X hX)

private theorem zero_scaled (p V : PTm n) (h : Γ ⊢[PRAAx] p ≐ zero) :
    Γ ⊢[PRAAx] qmul (signed p zero) V ≐ qzero :=
  (qmul_congr ((signed_congr_parts h (.eqRefl zero)).eqTrans signed_zero) (.eqRefl V)).eqTrans (qmul_zero_left V)

private theorem coefficient_congr (C N : PTm n) {e e' : PTm n} (h : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] exponentCoefficient C N e ≐ exponentCoefficient C N e' := by
  ipra_congr (exponentCoefficient (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl C, .eqRefl N, h]
    using [subst_exponentCoefficient]

section Diagonal

variable (Y N b Rc τ k d a : PTm n)

private theorem ef_dead (h : Γ ⊢[PRAAx] loweringTerm Y N b Rc τ k (d + shiftOf b k a) a ≐ qzero) :
    Γ ⊢[PRAAx] efCell Y N b Rc τ k d a a ≐ qzero :=
  (qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) h).eqTrans (qmul_zero_right _))).eqTrans (qmul_zero_right _)

private theorem fe_dead (h : Γ ⊢[PRAAx] raiseTerm Y N b Rc τ k (monus d (shiftOf b k a)) a ≐ qzero) :
    Γ ⊢[PRAAx] feCell Y N b Rc τ k d a a ≐ qzero :=
  (qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) h).eqTrans (qmul_zero_right _))).eqTrans (qmul_zero_right _)

private theorem colour_unit (hc : Γ ⊢[PRAAx] entry Rc a ≐ τ) :
    Γ ⊢[PRAAx] signed (eqb (entry Rc a) τ) zero ≐ qone :=
  (signed_congr_parts (eqb_of_eq hc) (.eqRefl zero)).eqTrans signed_one

/-- For a row of the colour `τ`, the diagonal cell of `E (F Y)` is `(β + 1) · α · Y[d]`. -/
theorem ef_diagonal (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hc : Γ ⊢[PRAAx] entry Rc a ≐ τ)
    (bound : Γ ⊢[PRAAx] neg (exponentCoefficient Y N d ≐ qzero) ⟶
      (lt (succ (dg b (pairT a k) d)) b ⋏ lt (succ (dg b (pairT a (succ k)) d)) b)) :
    Γ ⊢[PRAAx] efCell Y N b Rc τ k d a a ≐
      qmul (signed (succ (dg b (pairT a (succ k)) d) * dg b (pairT a k) d) zero) (exponentCoefficient Y N d) := by
  have back : Γ ⊢[PRAAx] monus (d + shiftOf b k a) (shiftOf b k a) ≐ d := add_monus _ _
  refine .orE (eq_or_ne (exponentCoefficient Y N d) qzero) ?_ ?_
  · have hV : (exponentCoefficient Y N d ≐ qzero) :: Γ ⊢[PRAAx] exponentCoefficient Y N d ≐ qzero := Prf.hyp0
    exact (ef_dead Y N b Rc τ k d a
        (lowering_term_null Y N b Rc τ k _ a ((coefficient_congr Y N back.wk).eqTrans hV))).eqTrans
      ((qmul_congr (.eqRefl _) hV).eqTrans (qmul_zero_right _)).eqSymm
  · have free : neg (exponentCoefficient Y N d ≐ qzero) :: Γ ⊢[PRAAx]
        lt (succ (dg b (pairT a k) d)) b ⋏ lt (succ (dg b (pairT a (succ k)) d)) b :=
      Prf.impE bound.wk Prf.hyp0
    refine .orE (lt_or_le zero (dg b (pairT a k) d)) ?_ ?_
    · have hα : lt zero (dg b (pairT a k) d) :: neg (exponentCoefficient Y N d ≐ qzero) :: Γ ⊢[PRAAx]
          lt zero (dg b (pairT a k) d) := Prf.hyp0
      have top := plus_move_hi b (pairT a k) (pairT a (succ k)) d hb.wk.wk (label_lt a k) hα free.andE₂.wk
      have present := lt_congr (.eqRefl zero) top.eqSymm (Order.lt_succ_of_le (zero_le _))
      have term := (lowering_term_live Y N b Rc τ k (d + shiftOf b k a) a hc.wk.wk present).eqTrans
        (euler_coefficient_congr Y N b (pairT a k) back.wk.wk)
      exact (qmul_congr (colour_unit Rc τ a hc).wk.wk
          (qmul_congr (signed_congr_parts top (.eqRefl zero)) term)).eqTrans
        ((one_left _ (qmul_canonical _ _)).eqTrans (scaled _ _ _))
    · have h0 : le (dg b (pairT a k) d) zero :: neg (exponentCoefficient Y N d ≐ qzero) :: Γ ⊢[PRAAx]
          dg b (pairT a k) d ≐ zero := le_antisymm Prf.hyp0 (zero_le _)
      exact (ef_dead Y N b Rc τ k d a
          (lowering_term_digit_zero Y N b Rc τ k _ a ((digit_congr b (pairT a k) back.wk.wk).eqTrans h0))).eqTrans
        (zero_scaled _ _ ((congrMul (.eqRefl _) h0).eqTrans (mul_zero _))).eqSymm

/-- For a row of the colour `τ`, the diagonal cell of `F (E Y)` is `(α + 1) · β · Y[d]`. -/
theorem fe_diagonal (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hc : Γ ⊢[PRAAx] entry Rc a ≐ τ)
    (bound : Γ ⊢[PRAAx] neg (exponentCoefficient Y N d ≐ qzero) ⟶
      (lt (succ (dg b (pairT a k) d)) b ⋏ lt (succ (dg b (pairT a (succ k)) d)) b)) :
    Γ ⊢[PRAAx] feCell Y N b Rc τ k d a a ≐
      qmul (signed (succ (dg b (pairT a k) d) * dg b (pairT a (succ k)) d) zero) (exponentCoefficient Y N d) := by
  refine .orE (lt_or_le zero (dg b (pairT a (succ k)) d)) ?_ ?_
  · have hβ : lt zero (dg b (pairT a (succ k)) d) :: Γ ⊢[PRAAx] lt zero (dg b (pairT a (succ k)) d) := Prf.hyp0
    have forth := minus_plus b (pairT a k) (pairT a (succ k)) d hb.wk hβ
    have raised : lt zero (dg b (pairT a (succ k)) d) :: Γ ⊢[PRAAx]
        raiseTerm Y N b Rc τ k (monus d (shiftOf b k a)) a ≐ eulerCoefficient Y N b (pairT a (succ k)) d :=
      (qmul_congr (colour_unit Rc τ a hc).wk (euler_coefficient_congr Y N b (pairT a (succ k)) forth)).eqTrans
        (one_left _ (qmul_canonical _ _))
    refine .orE (eq_or_ne (exponentCoefficient Y N d) qzero) ?_ ?_
    · have hV : (exponentCoefficient Y N d ≐ qzero) :: lt zero (dg b (pairT a (succ k)) d) :: Γ ⊢[PRAAx]
          exponentCoefficient Y N d ≐ qzero := Prf.hyp0
      exact (fe_dead Y N b Rc τ k d a
          (raised.wk.eqTrans ((qmul_congr (.eqRefl _) hV).eqTrans (qmul_zero_right _)))).eqTrans
        ((qmul_congr (.eqRefl _) hV).eqTrans (qmul_zero_right _)).eqSymm
    · have free : neg (exponentCoefficient Y N d ≐ qzero) :: lt zero (dg b (pairT a (succ k)) d) :: Γ ⊢[PRAAx]
          lt (succ (dg b (pairT a k) d)) b ⋏ lt (succ (dg b (pairT a (succ k)) d)) b :=
        Prf.impE bound.wk.wk Prf.hyp0
      have low := minus_move_lo b (pairT a k) (pairT a (succ k)) d hb.wk.wk (label_lt a k) hβ.wk free.andE₁
      have bit : neg (exponentCoefficient Y N d ≐ qzero) :: lt zero (dg b (pairT a (succ k)) d) :: Γ ⊢[PRAAx]
          loweringBit b Rc τ k d a ≐ one :=
        (congrMul (eqb_of_eq hc.wk.wk)
          ((Common.congrSg ((eq_add_of_le hβ.wk).eqTrans (succ_add _ _))).eqTrans (Signum.sg_succ _))).eqTrans
          (one_mul one)
      exact (qmul_congr ((signed_congr_parts bit (.eqRefl zero)).eqTrans signed_one)
          (qmul_congr (signed_congr_parts low (.eqRefl zero)) raised.wk)).eqTrans
        ((one_left _ (qmul_canonical _ _)).eqTrans (scaled _ _ _))
  · have h0 : le (dg b (pairT a (succ k)) d) zero :: Γ ⊢[PRAAx] dg b (pairT a (succ k)) d ≐ zero :=
      le_antisymm Prf.hyp0 (zero_le _)
    exact (zero_scaled _ _
        ((congrMul (.eqRefl (eqb (entry Rc a) τ)) ((Common.congrSg h0).eqTrans Signum.sg_zero)).eqTrans
          (mul_zero _))).eqTrans
      (zero_scaled _ _ ((congrMul (.eqRefl _) h0).eqTrans (mul_zero _))).eqSymm

private theorem other_colour (h : Γ ⊢[PRAAx] neg (entry Rc a ≐ τ)) :
    Γ ⊢[PRAAx] qadd (efCell Y N b Rc τ k d a a)
        (qmul (signed (eqb (entry Rc a) τ * dg b (pairT a (succ k)) d) zero) (exponentCoefficient Y N d)) ≐
      qadd (feCell Y N b Rc τ k d a a)
        (qmul (signed (eqb (entry Rc a) τ * dg b (pairT a k) d) zero) (exponentCoefficient Y N d)) := by
  have none (x : PTm n) : Γ ⊢[PRAAx] eqb (entry Rc a) τ * x ≐ zero :=
    (congrMul (eqb_of_ne h) (.eqRefl x)).eqTrans (zero_mul x)
  have left : Γ ⊢[PRAAx] efCell Y N b Rc τ k d a a ≐ qzero :=
    (qmul_congr ((signed_congr_parts (eqb_of_ne h) (.eqRefl zero)).eqTrans signed_zero) (.eqRefl _)).eqTrans
      (qmul_zero_left _)
  have right : Γ ⊢[PRAAx] feCell Y N b Rc τ k d a a ≐ qzero := zero_scaled _ _ (none _)
  exact (qadd_congr left (zero_scaled _ _ (none _))).eqTrans
    (qadd_congr right (zero_scaled _ _ (none _))).eqSymm

/-- The contribution of one row to the commutator of the raising derivation and the lowering
operator, at the degree `d`. The bound on the digits is needed for a row of the colour `τ` only. -/
theorem diagonal_cells (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (bound : Γ ⊢[PRAAx] entry Rc a ≐ τ ⟶ neg (exponentCoefficient Y N d ≐ qzero) ⟶
      (lt (succ (dg b (pairT a k) d)) b ⋏ lt (succ (dg b (pairT a (succ k)) d)) b)) :
    Γ ⊢[PRAAx] qadd (efCell Y N b Rc τ k d a a)
        (qmul (signed (eqb (entry Rc a) τ * dg b (pairT a (succ k)) d) zero) (exponentCoefficient Y N d)) ≐
      qadd (feCell Y N b Rc τ k d a a)
        (qmul (signed (eqb (entry Rc a) τ * dg b (pairT a k) d) zero) (exponentCoefficient Y N d)) := by
  refine .orE (eq_or_ne (entry Rc a) τ) ?_ (other_colour Y N b Rc τ k d a Prf.hyp0)
  have hc : (entry Rc a ≐ τ) :: Γ ⊢[PRAAx] entry Rc a ≐ τ := Prf.hyp0
  have bound' := Prf.impE bound.wk hc
  have unit (x : PTm n) : (entry Rc a ≐ τ) :: Γ ⊢[PRAAx] signed (eqb (entry Rc a) τ * x) zero ≐ signed x zero :=
    signed_congr_parts ((congrMul (eqb_of_eq hc) (.eqRefl x)).eqTrans (one_mul x)) (.eqRefl zero)
  have left := (qadd_congr (ef_diagonal Y N b Rc τ k d a hb.wk hc bound')
    (qmul_congr (unit (dg b (pairT a (succ k)) d)) (.eqRefl (exponentCoefficient Y N d)))).eqTrans
    (scaled_add _ _ _)
  have right := (qadd_congr (fe_diagonal Y N b Rc τ k d a hb.wk hc bound')
    (qmul_congr (unit (dg b (pairT a k) d)) (.eqRefl (exponentCoefficient Y N d)))).eqTrans (scaled_add _ _ _)
  exact left.eqTrans ((qmul_congr (signed_congr_parts (by ipra_ring) (.eqRefl zero)) (.eqRefl _)).eqTrans right.eqSymm)

end Diagonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueDiagonalCell
