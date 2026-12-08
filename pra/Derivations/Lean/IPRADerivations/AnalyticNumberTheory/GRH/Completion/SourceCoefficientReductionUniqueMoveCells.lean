import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueLowering

/-!
# The raising and the lowering of two different rows commute, summand by summand

Fix a radix `b`, row colours `Rc`, a colour `τ`, a column ordinal `k`, a buffer `Y` of horizon `N`
and a degree `d`. For a row `a` put `δ_a = shiftOf b k a = b ^ pairT a (k + 1) - b ^ pairT a k`.

* `raiseTerm Y N b Rc τ k x a` is the summand of the row `a` of the coefficient of degree `x` of the
  column-raising derivation `E = Σ x_{a,k} ∂/∂x_{a,k+1}` applied to `Y`:
  `[Rc[a] = τ] · dg b (pairT a (k + 1)) (x + δ_a) · Y[x + δ_a]`.
* `efCell Y N b Rc τ k d a a'` is the summand of the rows `a` (of `E`) and `a'` (of the lowering
  operator `F` of `SourceCoefficientReductionUniqueLowering`) of the coefficient of degree `d` of
  `E (F Y)`: `[Rc[a] = τ] · dg b (pairT a (k + 1)) (d + δ_a) · loweringTerm Y … (d + δ_a) a'`.
* `feCell Y N b Rc τ k d a' a` is the summand of the rows `a'` (of `F`) and `a` (of `E`) of the
  coefficient of degree `d` of `F (E Y)`:
  `loweringBit … d a' · dg b (pairT a' k) (d - δ_a') · raiseTerm Y … (d - δ_a') a`.

`cells_commute`: at a positive radix, for two different rows `a ≠ a'`,

    efCell Y N b Rc τ k d a a' ≐ feCell Y N b Rc τ k d a' a,

if the two degrees `(d + δ_a) - δ_a'` and `(d - δ_a') + δ_a` at which the cells read `Y` satisfy:
a nonzero coefficient of `Y` there implies that the digit at the label `pairT a k` is below `b - 1`.
The statement is for arbitrary terms in an arbitrary context; there is no condition on the degree
`d` itself.

The proof. If both moves are legitimate at `d` (the monomial of degree `d` contains `x_{a,k}` and
`x_{a',k+1}`, and the digits at `pairT a (k + 1)` and `pairT a' k` are below `b - 1`), the two cells
read `Y` at the same degree with the same digit scalars
(`SourceCoefficientReductionUniqueDigitMoves`). In every other case each of the two cells is zero:
its bit or one of its digit scalars is zero, or the degree at which it reads `Y` has the digit
`b - 1` at the label `pairT a k`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueMoveCells

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qmul subst_qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open LeanProofs.IPRA.Analysis.GaussianReciprocalHorner (qmul_associative)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra (qmul_commutative)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (pair_first)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open LeanProofs.IPRA.Signum (sg)
open SourceCoefficientReductionSemiEuler
  (digitScalar subst_digitScalar digit_congr digit_scalar_congr eulerCoefficient subst_eulerCoefficient)
open SourceCoefficientReductionSignedScalar (signed subst_signed signed_congr_parts signed_zero)
open SourceCoefficientReductionUniqueDigitMoves
open SourceCoefficientReductionUniqueLowering

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The cells -/

/-- The shift of the row `a`: `b ^ pairT a (k + 1) - b ^ pairT a k`. -/
abbrev shiftOf (b k a : PTm n) : PTm n := moveShift b (pairT a k) (pairT a (succ k))

/-- The summand of the row `a` of the coefficient of degree `x` of the column-raising derivation
applied to the buffer `Y` of horizon `N`. -/
def raiseTerm (Y N b Rc τ k x a : PTm n) : PTm n :=
  qmul (signed (eqb (entry Rc a) τ) zero) (eulerCoefficient Y N b (pairT a (succ k)) (x + shiftOf b k a))

/-- The summand of the rows `a` and `a'` of the coefficient of degree `d` of the raising derivation
applied to the lowered buffer. -/
def efCell (Y N b Rc τ k d a a' : PTm n) : PTm n :=
  qmul (signed (eqb (entry Rc a) τ) zero)
    (qmul (digitScalar b (pairT a (succ k)) (d + shiftOf b k a))
      (loweringTerm Y N b Rc τ k (d + shiftOf b k a) a'))

/-- The summand of the rows `a'` and `a` of the coefficient of degree `d` of the lowering operator
applied to the raised buffer. -/
def feCell (Y N b Rc τ k d a' a : PTm n) : PTm n :=
  qmul (signed (loweringBit b Rc τ k d a') zero)
    (qmul (digitScalar b (pairT a' k) (monus d (shiftOf b k a')))
      (raiseTerm Y N b Rc τ k (monus d (shiftOf b k a')) a))

ipra_subst raiseTerm [GaussianRationalHorner.subst_qmul, subst_signed, subst_eqb, subst_entry,
  subst_eulerCoefficient, subst_moveShift, PTm.subst_add, subst_pairT, ConciseIPRA.PTm.subst_succ,
  ConciseIPRA.PTm.subst_zero]
ipra_subst efCell [GaussianRationalHorner.subst_qmul, subst_signed, subst_eqb, subst_entry, subst_digitScalar,
  subst_loweringTerm, subst_moveShift, PTm.subst_add, subst_pairT, ConciseIPRA.PTm.subst_succ,
  ConciseIPRA.PTm.subst_zero]
ipra_subst feCell [GaussianRationalHorner.subst_qmul, subst_signed, subst_loweringBit, subst_digitScalar,
  subst_raiseTerm, subst_moveShift, PTm.subst_monus, subst_pairT, ConciseIPRA.PTm.subst_succ,
  ConciseIPRA.PTm.subst_zero]

/-! ## Elementary facts -/

private theorem scale_left (c u e : PTm n) : Γ ⊢[PRAAx] qmul c (qmul u e) ≐ qmul u (qmul c e) :=
  (qmul_associative c u e).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative c u) (.eqRefl e)).eqTrans (qmul_associative u c e))

/-- `A (B (C (D X))) = C (D (A (B X)))`. -/
private theorem exchange (A B C D X : PTm n) :
    Γ ⊢[PRAAx] qmul A (qmul B (qmul C (qmul D X))) ≐ qmul C (qmul D (qmul A (qmul B X))) :=
  (qmul_congr (.eqRefl A) (scale_left B C (qmul D X))).eqTrans
    ((scale_left A C (qmul B (qmul D X))).eqTrans
      (qmul_congr (.eqRefl C)
        ((qmul_congr (.eqRefl A) (scale_left B D X)).eqTrans (scale_left A D (qmul B X)))))

private theorem scalar_zero (b l e : PTm n) (h : Γ ⊢[PRAAx] dg b l e ≐ zero) :
    Γ ⊢[PRAAx] digitScalar b l e ≐ qzero :=
  (signed_congr_parts h (.eqRefl zero)).eqTrans signed_zero

private theorem coefficient_congr (C N : PTm n) {e e' : PTm n} (h : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] exponentCoefficient C N e ≐ exponentCoefficient C N e' := by
  ipra_congr (exponentCoefficient (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl C, .eqRefl N, h]
    using [subst_exponentCoefficient]

/-- The labels of two different rows are different. -/
theorem label_ne (x y u v : PTm n) (h : Γ ⊢[PRAAx] neg (x ≐ y)) : Γ ⊢[PRAAx] neg (pairT x u ≐ pairT y v) :=
  .impI (.impE h.wk (pair_first Prf.hyp0))

/-- `(d + s) - s' = (d - s') + s` if `s' ≤ d`. -/
theorem shift_commute (d s s' : PTm n) (h : Γ ⊢[PRAAx] le s' d) :
    Γ ⊢[PRAAx] monus (d + s) s' ≐ monus d s' + s := by
  have split := eq_add_of_le h
  have whole : Γ ⊢[PRAAx] d + s ≐ (monus d s' + s) + s' := by ipra_lc natEq split
  exact (congrMonus whole (.eqRefl _)).eqTrans (add_monus _ _)

/-- A lowering summand whose digit scalar is zero is zero. -/
theorem lowering_term_digit_zero (C N b Rc τ k d a : PTm n)
    (h : Γ ⊢[PRAAx] dg b (pairT a k) (monus d (shiftOf b k a)) ≐ zero) :
    Γ ⊢[PRAAx] loweringTerm C N b Rc τ k d a ≐ qzero :=
  (qmul_congr (.eqRefl _) ((qmul_congr (scalar_zero b _ _ h) (.eqRefl _)).eqTrans (qmul_zero_left _))).eqTrans
    (qmul_zero_right _)

section Cells

variable (Y N b Rc τ k d a a' : PTm n)

/-! ## Zero cells -/

private theorem ef_zero_of_outer (h : Γ ⊢[PRAAx] dg b (pairT a (succ k)) (d + shiftOf b k a) ≐ zero) :
    Γ ⊢[PRAAx] efCell Y N b Rc τ k d a a' ≐ qzero :=
  (qmul_congr (.eqRefl _) ((qmul_congr (scalar_zero b _ _ h) (.eqRefl _)).eqTrans (qmul_zero_left _))).eqTrans
    (qmul_zero_right _)

private theorem ef_zero_of_term (h : Γ ⊢[PRAAx] loweringTerm Y N b Rc τ k (d + shiftOf b k a) a' ≐ qzero) :
    Γ ⊢[PRAAx] efCell Y N b Rc τ k d a a' ≐ qzero :=
  (qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) h).eqTrans (qmul_zero_right _))).eqTrans (qmul_zero_right _)

private theorem fe_zero_of_digit (h : Γ ⊢[PRAAx] dg b (pairT a' k) (monus d (shiftOf b k a')) ≐ zero) :
    Γ ⊢[PRAAx] feCell Y N b Rc τ k d a' a ≐ qzero :=
  (qmul_congr (.eqRefl _) ((qmul_congr (scalar_zero b _ _ h) (.eqRefl _)).eqTrans (qmul_zero_left _))).eqTrans
    (qmul_zero_right _)

private theorem fe_zero_of_term (h : Γ ⊢[PRAAx] raiseTerm Y N b Rc τ k (monus d (shiftOf b k a')) a ≐ qzero) :
    Γ ⊢[PRAAx] feCell Y N b Rc τ k d a' a ≐ qzero :=
  (qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) h).eqTrans (qmul_zero_right _))).eqTrans (qmul_zero_right _)

private theorem raise_zero_of_digit (x : PTm n)
    (h : Γ ⊢[PRAAx] dg b (pairT a (succ k)) (x + shiftOf b k a) ≐ zero) :
    Γ ⊢[PRAAx] raiseTerm Y N b Rc τ k x a ≐ qzero :=
  (qmul_congr (.eqRefl _) ((qmul_congr (scalar_zero b _ _ h) (.eqRefl _)).eqTrans (qmul_zero_left _))).eqTrans
    (qmul_zero_right _)

private theorem raise_zero_of_value (x : PTm n)
    (h : Γ ⊢[PRAAx] exponentCoefficient Y N (x + shiftOf b k a) ≐ qzero) :
    Γ ⊢[PRAAx] raiseTerm Y N b Rc τ k x a ≐ qzero :=
  (qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) h).eqTrans (qmul_zero_right _))).eqTrans (qmul_zero_right _)

/-- A coefficient at a degree with the digit `b - 1` at the label `pairT a k` is zero, under the
bound on the support. -/
private theorem value_zero_of_full (y : PTm n)
    (bound : Γ ⊢[PRAAx] neg (exponentCoefficient Y N y ≐ qzero) ⟶ lt (succ (dg b (pairT a k) y)) b)
    (full : Γ ⊢[PRAAx] succ (dg b (pairT a k) y) ≐ b) : Γ ⊢[PRAAx] exponentCoefficient Y N y ≐ qzero :=
  .orE (eq_or_ne (exponentCoefficient Y N y) qzero) Prf.hyp0
    (lt_irrefl b _ (lt_congr full.wk (.eqRefl b) (.impE bound.wk Prf.hyp0)))

/-! ### The cell of `E (F Y)` -/

/-- The raising of the row `a` is not legitimate at `d`: no variable `x_{a,k}`. -/
private theorem ef_zero_borrow (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hne : Γ ⊢[PRAAx] neg (a ≐ a'))
    (bound : Γ ⊢[PRAAx] neg (exponentCoefficient Y N (monus (d + shiftOf b k a) (shiftOf b k a')) ≐ qzero) ⟶
      lt (succ (dg b (pairT a k) (monus (d + shiftOf b k a) (shiftOf b k a')))) b)
    (h : Γ ⊢[PRAAx] dg b (pairT a k) d ≐ zero) : Γ ⊢[PRAAx] efCell Y N b Rc τ k d a a' ≐ qzero := by
  have full := plus_move_borrow b (pairT a k) (pairT a (succ k)) d hb (label_lt a k) h
  refine ef_zero_of_term Y N b Rc τ k d a a' ?_
  refine .orE (lt_or_le zero (dg b (pairT a' (succ k)) (d + shiftOf b k a))) ?_ ?_
  · have present : lt zero (dg b (pairT a' (succ k)) (d + shiftOf b k a)) :: Γ ⊢[PRAAx]
        lt zero (dg b (pairT a' (succ k)) (d + shiftOf b k a)) := Prf.hyp0
    refine .orE (lt_or_eq_of_le (digit_lt b (pairT a' k) (d + shiftOf b k a) hb.wk)) ?_ ?_
    · have keep := minus_move_other b (pairT a' k) (pairT a' (succ k)) (d + shiftOf b k a) (pairT a k) hb.wk.wk
        (label_lt a' k) present.wk Prf.hyp0 (label_ne a a' k k hne.wk.wk) (label_ne a a' k (succ k) hne.wk.wk)
      exact lowering_term_null Y N b Rc τ k _ a'
        (value_zero_of_full Y N b k a _ bound.wk.wk ((congrSucc keep).eqTrans full.wk.wk))
    · exact lowering_term_digit_zero Y N b Rc τ k _ a'
        (minus_move_carry b (pairT a' k) (pairT a' (succ k)) (d + shiftOf b k a) hb.wk.wk (label_lt a' k)
          present.wk Prf.hyp0)
  · exact lowering_term_absent Y N b Rc τ k _ a' (le_antisymm Prf.hyp0 (zero_le _))

/-- The raising of the row `a` is not legitimate at `d`: the digit at `pairT a (k + 1)` is full. -/
private theorem ef_zero_carry (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hα : Γ ⊢[PRAAx] lt zero (dg b (pairT a k) d)) (h : Γ ⊢[PRAAx] succ (dg b (pairT a (succ k)) d) ≐ b) :
    Γ ⊢[PRAAx] efCell Y N b Rc τ k d a a' ≐ qzero :=
  ef_zero_of_outer Y N b Rc τ k d a a'
    (plus_move_carry b (pairT a k) (pairT a (succ k)) d hb (label_lt a k) hα h)

section Legit

variable (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hne : Γ ⊢[PRAAx] neg (a ≐ a'))

include hb hne

/-- After a legitimate raising of the row `a`, the digit at `pairT a' (k + 1)` is unchanged. -/
private theorem raised_hi (hα : Γ ⊢[PRAAx] lt zero (dg b (pairT a k) d))
    (hβ : Γ ⊢[PRAAx] lt (succ (dg b (pairT a (succ k)) d)) b) :
    Γ ⊢[PRAAx] dg b (pairT a' (succ k)) (d + shiftOf b k a) ≐ dg b (pairT a' (succ k)) d :=
  plus_move_other b (pairT a k) (pairT a (succ k)) d (pairT a' (succ k)) hb (label_lt a k) hα hβ
    (label_ne a' a (succ k) k (Order.ne_symm hne)) (label_ne a' a (succ k) (succ k) (Order.ne_symm hne))

/-- After a legitimate raising of the row `a`, the digit at `pairT a' k` is unchanged. -/
private theorem raised_lo (hα : Γ ⊢[PRAAx] lt zero (dg b (pairT a k) d))
    (hβ : Γ ⊢[PRAAx] lt (succ (dg b (pairT a (succ k)) d)) b) :
    Γ ⊢[PRAAx] dg b (pairT a' k) (d + shiftOf b k a) ≐ dg b (pairT a' k) d :=
  plus_move_other b (pairT a k) (pairT a (succ k)) d (pairT a' k) hb (label_lt a k) hα hβ
    (label_ne a' a k k (Order.ne_symm hne)) (label_ne a' a k (succ k) (Order.ne_symm hne))

/-- After a legitimate lowering of the row `a'`, the digit at `pairT a k` is unchanged. -/
private theorem lowered_lo (hβ' : Γ ⊢[PRAAx] lt zero (dg b (pairT a' (succ k)) d))
    (hα' : Γ ⊢[PRAAx] lt (succ (dg b (pairT a' k) d)) b) :
    Γ ⊢[PRAAx] dg b (pairT a k) (monus d (shiftOf b k a')) ≐ dg b (pairT a k) d :=
  minus_move_other b (pairT a' k) (pairT a' (succ k)) d (pairT a k) hb (label_lt a' k) hβ' hα'
    (label_ne a a' k k hne) (label_ne a a' k (succ k) hne)

/-- After a legitimate lowering of the row `a'`, the digit at `pairT a (k + 1)` is unchanged. -/
private theorem lowered_hi (hβ' : Γ ⊢[PRAAx] lt zero (dg b (pairT a' (succ k)) d))
    (hα' : Γ ⊢[PRAAx] lt (succ (dg b (pairT a' k) d)) b) :
    Γ ⊢[PRAAx] dg b (pairT a (succ k)) (monus d (shiftOf b k a')) ≐ dg b (pairT a (succ k)) d :=
  minus_move_other b (pairT a' k) (pairT a' (succ k)) d (pairT a (succ k)) hb (label_lt a' k) hβ' hα'
    (label_ne a a' (succ k) k hne) (label_ne a a' (succ k) (succ k) hne)

/-- After a legitimate raising of `a`: no variable `x_{a',k+1}` to lower. -/
private theorem ef_zero_absent (hα : Γ ⊢[PRAAx] lt zero (dg b (pairT a k) d))
    (hβ : Γ ⊢[PRAAx] lt (succ (dg b (pairT a (succ k)) d)) b)
    (h : Γ ⊢[PRAAx] dg b (pairT a' (succ k)) d ≐ zero) : Γ ⊢[PRAAx] efCell Y N b Rc τ k d a a' ≐ qzero :=
  ef_zero_of_term Y N b Rc τ k d a a'
    (lowering_term_absent Y N b Rc τ k _ a' ((raised_hi b k d a a' hb hne hα hβ).eqTrans h))

/-- After a legitimate raising of `a`: the digit at `pairT a' k` is full. -/
private theorem ef_zero_full (hα : Γ ⊢[PRAAx] lt zero (dg b (pairT a k) d))
    (hβ : Γ ⊢[PRAAx] lt (succ (dg b (pairT a (succ k)) d)) b)
    (hβ' : Γ ⊢[PRAAx] lt zero (dg b (pairT a' (succ k)) d))
    (h : Γ ⊢[PRAAx] succ (dg b (pairT a' k) d) ≐ b) : Γ ⊢[PRAAx] efCell Y N b Rc τ k d a a' ≐ qzero :=
  ef_zero_of_term Y N b Rc τ k d a a'
    (lowering_term_digit_zero Y N b Rc τ k _ a'
      (minus_move_carry b (pairT a' k) (pairT a' (succ k)) (d + shiftOf b k a) hb (label_lt a' k)
        (lt_congr (.eqRefl _) (raised_hi b k d a a' hb hne hα hβ).eqSymm hβ')
        ((congrSucc (raised_lo b k d a a' hb hne hα hβ)).eqTrans h)))

/-! ### The cell of `F (E Y)` -/

omit hb hne in
/-- No variable `x_{a',k+1}` to lower at `d`. -/
private theorem fe_zero_absent (h : Γ ⊢[PRAAx] dg b (pairT a' (succ k)) d ≐ zero) :
    Γ ⊢[PRAAx] feCell Y N b Rc τ k d a' a ≐ qzero :=
  (qmul_congr ((signed_congr_parts
    ((congrMul (.eqRefl (eqb (entry Rc a') τ)) ((Common.congrSg h).eqTrans Signum.sg_zero)).eqTrans (mul_zero _))
    (.eqRefl zero)).eqTrans signed_zero) (.eqRefl _)).eqTrans (qmul_zero_left _)

omit hne in
/-- The lowering of the row `a'` is not legitimate at `d`: the digit at `pairT a' k` is full. -/
private theorem fe_zero_full (hβ' : Γ ⊢[PRAAx] lt zero (dg b (pairT a' (succ k)) d))
    (h : Γ ⊢[PRAAx] succ (dg b (pairT a' k) d) ≐ b) : Γ ⊢[PRAAx] feCell Y N b Rc τ k d a' a ≐ qzero :=
  fe_zero_of_digit Y N b Rc τ k d a a'
    (minus_move_carry b (pairT a' k) (pairT a' (succ k)) d hb (label_lt a' k) hβ' h)

/-- After a legitimate lowering of `a'`: no variable `x_{a,k}` to raise. -/
private theorem fe_zero_borrow (hβ' : Γ ⊢[PRAAx] lt zero (dg b (pairT a' (succ k)) d))
    (hα' : Γ ⊢[PRAAx] lt (succ (dg b (pairT a' k) d)) b)
    (bound : Γ ⊢[PRAAx] neg (exponentCoefficient Y N (monus d (shiftOf b k a') + shiftOf b k a) ≐ qzero) ⟶
      lt (succ (dg b (pairT a k) (monus d (shiftOf b k a') + shiftOf b k a))) b)
    (h : Γ ⊢[PRAAx] dg b (pairT a k) d ≐ zero) : Γ ⊢[PRAAx] feCell Y N b Rc τ k d a' a ≐ qzero :=
  fe_zero_of_term Y N b Rc τ k d a a'
    (raise_zero_of_value Y N b Rc τ k a _
      (value_zero_of_full Y N b k a _ bound
        (plus_move_borrow b (pairT a k) (pairT a (succ k)) (monus d (shiftOf b k a')) hb (label_lt a k)
          ((lowered_lo b k d a a' hb hne hβ' hα').eqTrans h))))

/-- After a legitimate lowering of `a'`: the digit at `pairT a (k + 1)` is full. -/
private theorem fe_zero_carry (hβ' : Γ ⊢[PRAAx] lt zero (dg b (pairT a' (succ k)) d))
    (hα' : Γ ⊢[PRAAx] lt (succ (dg b (pairT a' k) d)) b) (hα : Γ ⊢[PRAAx] lt zero (dg b (pairT a k) d))
    (h : Γ ⊢[PRAAx] succ (dg b (pairT a (succ k)) d) ≐ b) : Γ ⊢[PRAAx] feCell Y N b Rc τ k d a' a ≐ qzero :=
  fe_zero_of_term Y N b Rc τ k d a a'
    (raise_zero_of_digit Y N b Rc τ k a _
      (plus_move_carry b (pairT a k) (pairT a (succ k)) (monus d (shiftOf b k a')) hb (label_lt a k)
        (lt_congr (.eqRefl _) (lowered_lo b k d a a' hb hne hβ' hα').eqSymm hα)
        ((congrSucc (lowered_hi b k d a a' hb hne hβ' hα')).eqTrans h)))

/-! ## Two legitimate moves -/

/-- If both moves are legitimate at `d`, the two cells are equal. -/
theorem cells_agree_of_legit (hα : Γ ⊢[PRAAx] lt zero (dg b (pairT a k) d))
    (hβ : Γ ⊢[PRAAx] lt (succ (dg b (pairT a (succ k)) d)) b)
    (hβ' : Γ ⊢[PRAAx] lt zero (dg b (pairT a' (succ k)) d))
    (hα' : Γ ⊢[PRAAx] lt (succ (dg b (pairT a' k) d)) b) :
    Γ ⊢[PRAAx] efCell Y N b Rc τ k d a a' ≐ feCell Y N b Rc τ k d a' a := by
  have e1 := raised_hi b k d a a' hb hne hα hβ
  have e2 := raised_lo b k d a a' hb hne hα hβ
  have f1 := lowered_lo b k d a a' hb hne hβ' hα'
  have f2 := lowered_hi b k d a a' hb hne hβ' hα'
  have fits : Γ ⊢[PRAAx] le (shiftOf b k a') d :=
    le_trans (Common.monus_le_self _ _) (power_le_of_digit b (pairT a' (succ k)) d hb hβ')
  have degree := shift_commute d (shiftOf b k a) (shiftOf b k a') fits
  have outer : Γ ⊢[PRAAx] dg b (pairT a (succ k)) (d + shiftOf b k a) ≐
      dg b (pairT a (succ k)) (monus d (shiftOf b k a') + shiftOf b k a) :=
    (plus_move_hi b (pairT a k) (pairT a (succ k)) d hb (label_lt a k) hα hβ).eqTrans
      ((congrSucc f2.eqSymm).eqTrans
        (plus_move_hi b (pairT a k) (pairT a (succ k)) (monus d (shiftOf b k a')) hb (label_lt a k)
          (lt_congr (.eqRefl _) f1.eqSymm hα) (lt_congr (congrSucc f2.eqSymm) (.eqRefl b) hβ)).eqSymm)
  have inner : Γ ⊢[PRAAx] dg b (pairT a' k) (monus (d + shiftOf b k a) (shiftOf b k a')) ≐
      dg b (pairT a' k) (monus d (shiftOf b k a')) :=
    (minus_move_lo b (pairT a' k) (pairT a' (succ k)) (d + shiftOf b k a) hb (label_lt a' k)
      (lt_congr (.eqRefl _) e1.eqSymm hβ') (lt_congr (congrSucc e2.eqSymm) (.eqRefl b) hα')).eqTrans
      ((congrSucc e2).eqTrans
        (minus_move_lo b (pairT a' k) (pairT a' (succ k)) d hb (label_lt a' k) hβ' hα').eqSymm)
  have bit : Γ ⊢[PRAAx] loweringBit b Rc τ k (d + shiftOf b k a) a' ≐ loweringBit b Rc τ k d a' :=
    congrMul (.eqRefl (eqb (entry Rc a') τ)) (Common.congrSg e1)
  have aligned : Γ ⊢[PRAAx] efCell Y N b Rc τ k d a a' ≐
      qmul (signed (eqb (entry Rc a) τ) zero)
        (qmul (digitScalar b (pairT a (succ k)) (monus d (shiftOf b k a') + shiftOf b k a))
          (qmul (signed (loweringBit b Rc τ k d a') zero)
            (qmul (digitScalar b (pairT a' k) (monus d (shiftOf b k a')))
              (exponentCoefficient Y N (monus d (shiftOf b k a') + shiftOf b k a))))) :=
    qmul_congr (.eqRefl _)
      (qmul_congr (signed_congr_parts outer (.eqRefl zero))
        (qmul_congr (signed_congr_parts bit (.eqRefl zero))
          (qmul_congr (signed_congr_parts inner (.eqRefl zero)) (coefficient_congr Y N degree))))
  exact aligned.eqTrans (exchange _ _ _ _ _)

/-- A nonzero cell of `E (F Y)` is equal to the cell of `F (E Y)`. -/
private theorem ef_live_agree
    (bound : Γ ⊢[PRAAx] neg (exponentCoefficient Y N (monus (d + shiftOf b k a) (shiftOf b k a')) ≐ qzero) ⟶
      lt (succ (dg b (pairT a k) (monus (d + shiftOf b k a) (shiftOf b k a')))) b)
    (live : Γ ⊢[PRAAx] neg (efCell Y N b Rc τ k d a a' ≐ qzero)) :
    Γ ⊢[PRAAx] efCell Y N b Rc τ k d a a' ≐ feCell Y N b Rc τ k d a' a := by
  have hα : Γ ⊢[PRAAx] lt zero (dg b (pairT a k) d) :=
    .orE (lt_or_le zero (dg b (pairT a k) d)) Prf.hyp0
      (.botE _ (.impE live.wk (ef_zero_borrow Y N b Rc τ k d a a' hb.wk hne.wk bound.wk
        (le_antisymm Prf.hyp0 (zero_le _)))))
  have hβ : Γ ⊢[PRAAx] lt (succ (dg b (pairT a (succ k)) d)) b :=
    .orE (lt_or_eq_of_le (digit_lt b (pairT a (succ k)) d hb)) Prf.hyp0
      (.botE _ (.impE live.wk (ef_zero_carry Y N b Rc τ k d a a' hb.wk hα.wk Prf.hyp0)))
  have hβ' : Γ ⊢[PRAAx] lt zero (dg b (pairT a' (succ k)) d) :=
    .orE (lt_or_le zero (dg b (pairT a' (succ k)) d)) Prf.hyp0
      (.botE _ (.impE live.wk (ef_zero_absent Y N b Rc τ k d a a' hb.wk hne.wk hα.wk hβ.wk
        (le_antisymm Prf.hyp0 (zero_le _)))))
  have hα' : Γ ⊢[PRAAx] lt (succ (dg b (pairT a' k) d)) b :=
    .orE (lt_or_eq_of_le (digit_lt b (pairT a' k) d hb)) Prf.hyp0
      (.botE _ (.impE live.wk (ef_zero_full Y N b Rc τ k d a a' hb.wk hne.wk hα.wk hβ.wk hβ'.wk Prf.hyp0)))
  exact cells_agree_of_legit Y N b Rc τ k d a a' hb hne hα hβ hβ' hα'

/-- A nonzero cell of `F (E Y)` is equal to the cell of `E (F Y)`. -/
private theorem fe_live_agree
    (bound : Γ ⊢[PRAAx] neg (exponentCoefficient Y N (monus d (shiftOf b k a') + shiftOf b k a) ≐ qzero) ⟶
      lt (succ (dg b (pairT a k) (monus d (shiftOf b k a') + shiftOf b k a))) b)
    (live : Γ ⊢[PRAAx] neg (feCell Y N b Rc τ k d a' a ≐ qzero)) :
    Γ ⊢[PRAAx] efCell Y N b Rc τ k d a a' ≐ feCell Y N b Rc τ k d a' a := by
  have hβ' : Γ ⊢[PRAAx] lt zero (dg b (pairT a' (succ k)) d) :=
    .orE (lt_or_le zero (dg b (pairT a' (succ k)) d)) Prf.hyp0
      (.botE _ (.impE live.wk (fe_zero_absent Y N b Rc τ k d a a' (le_antisymm Prf.hyp0 (zero_le _)))))
  have hα' : Γ ⊢[PRAAx] lt (succ (dg b (pairT a' k) d)) b :=
    .orE (lt_or_eq_of_le (digit_lt b (pairT a' k) d hb)) Prf.hyp0
      (.botE _ (.impE live.wk (fe_zero_full Y N b Rc τ k d a a' hb.wk hβ'.wk Prf.hyp0)))
  have hα : Γ ⊢[PRAAx] lt zero (dg b (pairT a k) d) :=
    .orE (lt_or_le zero (dg b (pairT a k) d)) Prf.hyp0
      (.botE _ (.impE live.wk (fe_zero_borrow Y N b Rc τ k d a a' hb.wk hne.wk hβ'.wk hα'.wk bound.wk
        (le_antisymm Prf.hyp0 (zero_le _)))))
  have hβ : Γ ⊢[PRAAx] lt (succ (dg b (pairT a (succ k)) d)) b :=
    .orE (lt_or_eq_of_le (digit_lt b (pairT a (succ k)) d hb)) Prf.hyp0
      (.botE _ (.impE live.wk (fe_zero_carry Y N b Rc τ k d a a' hb.wk hne.wk hβ'.wk hα'.wk hα.wk Prf.hyp0)))
  exact cells_agree_of_legit Y N b Rc τ k d a a' hb hne hα hβ hβ' hα'

/-- For two different rows `a ≠ a'` the cell of `E (F Y)` for the rows `a`, `a'` is the cell of
`F (E Y)` for the rows `a'`, `a`, if at the two degrees at which the cells read `Y` a nonzero
coefficient implies that the digit at the label `pairT a k` is below `b - 1`. -/
theorem cells_commute
    (bound₁ : Γ ⊢[PRAAx] neg (exponentCoefficient Y N (monus (d + shiftOf b k a) (shiftOf b k a')) ≐ qzero) ⟶
      lt (succ (dg b (pairT a k) (monus (d + shiftOf b k a) (shiftOf b k a')))) b)
    (bound₂ : Γ ⊢[PRAAx] neg (exponentCoefficient Y N (monus d (shiftOf b k a') + shiftOf b k a) ≐ qzero) ⟶
      lt (succ (dg b (pairT a k) (monus d (shiftOf b k a') + shiftOf b k a))) b) :
    Γ ⊢[PRAAx] efCell Y N b Rc τ k d a a' ≐ feCell Y N b Rc τ k d a' a := by
  refine .orE (eq_or_ne (efCell Y N b Rc τ k d a a') qzero) ?_
    (ef_live_agree Y N b Rc τ k d a a' hb.wk hne.wk bound₁.wk Prf.hyp0)
  refine .orE (eq_or_ne (feCell Y N b Rc τ k d a' a) qzero) (Prf.hyp1.eqTrans Prf.hyp0.eqSymm)
    (fe_live_agree Y N b Rc τ k d a a' hb.wk.wk hne.wk.wk bound₂.wk.wk Prf.hyp0)

end Legit

end Cells

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueMoveCells
