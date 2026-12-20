import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueMoveCells
import IPRADerivations.Analysis.Polynomials.Determinants.GaussianPolynomialDeterminantTerms
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalMultiples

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
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qadd qmul qmul_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianNaturalMultiples (multiple_null multiple_congr zero_scaled)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open SourceCoefficientReductionSemiEuler (digit_congr eulerCoefficient euler_coefficient_congr)
open SourceCoefficientReductionSignedScalar (signed signed_congr_parts signed_one)
open SourceCoefficientReductionUniqueDigitMoves
open SourceCoefficientReductionUniqueLowering
open SourceCoefficientReductionUniqueMoveCells
  (shiftOf raiseTerm efCell feCell lowering_term_digit_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Analysis.GaussianNaturalMultiples (signed_prod scaled scaled_add)

private theorem coefficient_congr (C N : PTm n) {e e' : PTm n} (h : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] exponentCoefficient C N e ≐ exponentCoefficient C N e' := by
  ipra_congr (exponentCoefficient (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl C, .eqRefl N, h]

section Diagonal

variable (Y N b Rc τ k d a : PTm n)

private theorem ef_dead (h : Γ ⊢[PRAAx] loweringTerm Y N b Rc τ k (d + shiftOf b k a) a ≐ qzero) :
    Γ ⊢[PRAAx] efCell Y N b Rc τ k d a a ≐ qzero :=
  multiple_null (multiple_null h)

private theorem fe_dead (h : Γ ⊢[PRAAx] raiseTerm Y N b Rc τ k (monus d (shiftOf b k a)) a ≐ qzero) :
    Γ ⊢[PRAAx] feCell Y N b Rc τ k d a a ≐ qzero :=
  multiple_null (multiple_null h)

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
  · ipra_branch hV with [back]
    exact (ef_dead Y N b Rc τ k d a
        (lowering_term_null Y N b Rc τ k _ a ((coefficient_congr Y N back).eqTrans hV))).eqTrans
      (multiple_null hV).eqSymm
  · ipra_branch hlive with [hb, hc, bound, back]
    have free := Prf.impE bound hlive
    refine .orE (lt_or_le zero (dg b (pairT a k) d)) ?_ ?_
    · ipra_branch hα with [hb, hc, back, free]
      have top := plus_move_hi b (pairT a k) (pairT a (succ k)) d hb (label_lt a k) hα free.andE₂
      have present := lt_congr (.eqRefl zero) top.eqSymm (Order.lt_succ_of_le (zero_le _))
      have term := (lowering_term_live Y N b Rc τ k (d + shiftOf b k a) a hc present).eqTrans
        (euler_coefficient_congr Y N b (pairT a k) back)
      exact (qmul_congr (colour_unit Rc τ a hc)
          (multiple_congr top term)).eqTrans
        ((one_mul_canonical _ (qmul_canonical _ _)).eqTrans (scaled _ _ _))
    · ipra_branch hle with [back]
      have h0 := le_antisymm hle (zero_le _)
      exact (ef_dead Y N b Rc τ k d a
          (lowering_term_digit_zero Y N b Rc τ k _ a ((digit_congr b (pairT a k) back).eqTrans h0))).eqTrans
        (zero_scaled _ _ ((congrMul (.eqRefl _) h0).eqTrans (mul_zero _))).eqSymm

/-- For a row of the colour `τ`, the diagonal cell of `F (E Y)` is `(α + 1) · β · Y[d]`. -/
theorem fe_diagonal (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hc : Γ ⊢[PRAAx] entry Rc a ≐ τ)
    (bound : Γ ⊢[PRAAx] neg (exponentCoefficient Y N d ≐ qzero) ⟶
      (lt (succ (dg b (pairT a k) d)) b ⋏ lt (succ (dg b (pairT a (succ k)) d)) b)) :
    Γ ⊢[PRAAx] feCell Y N b Rc τ k d a a ≐
      qmul (signed (succ (dg b (pairT a k) d) * dg b (pairT a (succ k)) d) zero) (exponentCoefficient Y N d) := by
  refine .orE (lt_or_le zero (dg b (pairT a (succ k)) d)) ?_ ?_
  · ipra_branch hβ with [hb, hc, bound]
    have forth := minus_plus b (pairT a k) (pairT a (succ k)) d hb hβ
    have raised : lt zero (dg b (pairT a (succ k)) d) :: Γ ⊢[PRAAx]
        raiseTerm Y N b Rc τ k (monus d (shiftOf b k a)) a ≐ eulerCoefficient Y N b (pairT a (succ k)) d :=
      (qmul_congr (colour_unit Rc τ a hc) (euler_coefficient_congr Y N b (pairT a (succ k)) forth)).eqTrans
        (one_mul_canonical _ (qmul_canonical _ _))
    refine .orE (eq_or_ne (exponentCoefficient Y N d) qzero) ?_ ?_
    · ipra_branch hV with [raised]
      exact (fe_dead Y N b Rc τ k d a
          (raised.eqTrans (multiple_null hV))).eqTrans
        (multiple_null hV).eqSymm
    · ipra_branch hlive with [hb, hc, bound, hβ, raised]
      have free := Prf.impE bound hlive
      have low := minus_move_lo b (pairT a k) (pairT a (succ k)) d hb (label_lt a k) hβ free.andE₁
      have bit : neg (exponentCoefficient Y N d ≐ qzero) :: lt zero (dg b (pairT a (succ k)) d) :: Γ ⊢[PRAAx]
          loweringBit b Rc τ k d a ≐ one :=
        (congrMul (eqb_of_eq hc)
          ((Common.congrSg ((eq_add_of_le hβ).eqTrans (succ_add _ _))).eqTrans (Signum.sg_succ _))).eqTrans
          (one_mul one)
      exact (qmul_congr ((signed_congr_parts bit (.eqRefl zero)).eqTrans signed_one)
          (multiple_congr low raised)).eqTrans
        ((one_mul_canonical _ (qmul_canonical _ _)).eqTrans (scaled _ _ _))
  · ipra_branch hle
    have h0 := le_antisymm hle (zero_le _)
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
    zero_scaled _ _ (eqb_of_ne h)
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
  ipra_branch hc with [hb, bound]
  have bound' := Prf.impE bound hc
  have unit (x : PTm n) : (entry Rc a ≐ τ) :: Γ ⊢[PRAAx] signed (eqb (entry Rc a) τ * x) zero ≐ signed x zero :=
    signed_congr_parts ((congrMul (eqb_of_eq hc) (.eqRefl x)).eqTrans (one_mul x)) (.eqRefl zero)
  have left := (qadd_congr (ef_diagonal Y N b Rc τ k d a hb hc bound')
    (qmul_congr (unit (dg b (pairT a (succ k)) d)) (.eqRefl (exponentCoefficient Y N d)))).eqTrans
    (scaled_add _ _ _)
  have right := (qadd_congr (fe_diagonal Y N b Rc τ k d a hb hc bound')
    (qmul_congr (unit (dg b (pairT a k) d)) (.eqRefl (exponentCoefficient Y N d)))).eqTrans (scaled_add _ _ _)
  exact left.eqTrans ((multiple_congr (by ipra_ring) (.eqRefl _)).eqTrans right.eqSymm)

end Diagonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueDiagonalCell
