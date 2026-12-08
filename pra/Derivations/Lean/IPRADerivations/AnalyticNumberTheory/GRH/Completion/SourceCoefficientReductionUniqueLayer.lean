import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueInterlacing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueWeightClass
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation

/-!
# The interlacing bounds at the leading degree of a semi-invariant row

Let `X` be a coefficient buffer of horizon `H` and `e` a degree. `layerRow X H b L Q u e` is the buffer of the
same horizon that holds the canonical forms of the coefficients of `X` at the degrees `d` whose digits in
the rows `a` with `u < a < Q` and the columns below `L` are those of `e`, and zero at the other degrees.

Conditions on `X` (a coefficient is live if its canonical form is not the zero code):

* `digitLaw X H b Q L`: at a live degree every digit at a label `pairT a k`, `a < Q`, is below `b - 1`, and
  it is zero for `L ≤ k`;
* `raisedClass X H b Rc Q`: condition (R) of the class of `SourceCoefficientReductionSemiClass`;
* `keyTop X H b L Q e`: every live degree `d` has `orderKey Q d ≤ orderKey Q e`.

Proved, for arbitrary terms in an arbitrary context, under these conditions:

* `layer_killed`: the raising derivation of the colour `τ` and the column `k` over the rows up to `u` alone
  kills `layerRow X H b L Q u e`;
* `layer_leveled`: the buffer has the weights `Σ_{a ≤ u, Rc[a] = τ} dg b (pairT a j) e`, `j = k, k + 1`, if `X` has
  constant weights for the colour `τ` and these columns;
* `leading_interlacing`: if `e` is live, then for every row `u < Q`, with `τ = Rc[u]`,

      dg b (pairT u k) e + Σ_{a ≤ u, Rc[a] = τ} dg b (pairT a (k + 1)) e ≤ Σ_{a ≤ u, Rc[a] = τ} dg b (pairT a k) e.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueLayer

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner
  (qzero qadd qmul subst_qzero canonical qmul_canonical canonical_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision
  (qzero_canonical qadd_congr qmul_congr qmul_zero_left qmul_zero_right)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (termsEqual)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (zeroTerms sum_zero_of_terms)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside exponent_inside)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_eq recode_canonical)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.BoundedSyntax
  (BFm formula bit bit_subst bounded_reflection bit_cases bit_zero_iff)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open SourceCoefficientReductionSemiClass (raisedClass raised_class_at)
open SourceCoefficientReductionSemiColumn
  (rowVanishes subst_rowVanishes vanishes_at columnDerived columnData subst_columnData colourBody labelBody)
open SourceCoefficientReductionSemiDerivation
  (raisingSum raisingData subst_raisingData raisingBody raising_body_at derived_row_coefficient)
open SourceCoefficientReductionSignedScalar (signed signed_congr_parts signed_zero)
open SourceCoefficientReductionUniqueCommutator (subst_columnDerived raising_term_explicit)
open SourceCoefficientReductionUniqueDescent (canonicalRow)
open SourceCoefficientReductionUniqueDigitMoves
open SourceCoefficientReductionUniqueInterlacing (rowBounded interlacing_bound)
open SourceCoefficientReductionUniqueIterate (digit_le_colour_digits)
open SourceCoefficientReductionUniqueLoweredWeight (leveled)
open SourceCoefficientReductionUniqueMoveCells (shiftOf raiseTerm subst_raiseTerm label_ne)
open SourceCoefficientReductionUniqueRowCode
open SourceCoefficientReductionUniqueWeight
  (digitBody digitData subst_digitData digit_body_at colourDigits subst_colourDigits)
open SourceCoefficientReductionUniqueWeightClass (weightAt subst_weightAt weight_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "shiftBody" => SourceCoefficientReductionSemiColumn.shiftBody

/-! ## The bit of the degrees of a layer -/

private def aboveSyntax (b L Q u d e : PTm n) : BFm n :=
  .all Q (.imp (.lt (Syn.shift u) (var 0))
    (.all (Syn.shift L)
      (.eq (dg (Syn.shift (Syn.shift b)) (pairT (Syn.shift (var 0)) (var 0)) (Syn.shift (Syn.shift d)))
        (dg (Syn.shift (Syn.shift b)) (pairT (Syn.shift (var 0)) (var 0)) (Syn.shift (Syn.shift e))))))

private theorem above_formula (b L Q u d e : PTm n) :
    formula (aboveSyntax b L Q u d e) = sameAbove b L Q u d e := rfl

private def aboveChecker : BFm 6 := aboveSyntax (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)

/-- The bit of `sameAbove b L Q u d e`. -/
def aboveBit (b L Q u d e : PTm n) : PTm n := bit aboveChecker ![b, L, Q, u, d, e]

theorem subst_aboveBit {m : ℕ} (σ : Fin n → PTm m) (b L Q u d e : PTm n) :
    Syn.subst σ (aboveBit b L Q u d e) =
      aboveBit (Syn.subst σ b) (Syn.subst σ L) (Syn.subst σ Q) (Syn.subst σ u) (Syn.subst σ d) (Syn.subst σ e) := by
  simp only [aboveBit, bit_subst]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem above_instance (b L Q u d e : PTm n) :
    (formula aboveChecker).subst ![b, L, Q, u, d, e] = sameAbove b L Q u d e := by
  rw [aboveChecker, above_formula, subst_sameAbove]
  rfl

theorem above_bit_one (b L Q u d e : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (aboveBit b L Q u d e ≐ one) (sameAbove b L Q u d e) := by
  have h := bounded_reflection (Γ := Γ) aboveChecker ![b, L, Q, u, d, e]
  rwa [above_instance] at h

theorem above_bit_zero (b L Q u d e : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (aboveBit b L Q u d e ≐ zero) (neg (sameAbove b L Q u d e)) := by
  have h := bit_zero_iff (Γ := Γ) aboveChecker ![b, L, Q, u, d, e]
  rwa [above_instance] at h

theorem same_above_or (b L Q u d e : PTm n) :
    Γ ⊢[PRAAx] sameAbove b L Q u d e ⋎ neg (sameAbove b L Q u d e) :=
  .orE (bit_cases aboveChecker ![b, L, Q, u, d, e]) (.orI₂ ((above_bit_zero b L Q u d e).iffMp Prf.hyp0))
    (.orI₁ ((above_bit_one b L Q u d e).iffMp Prf.hyp0))

/-! ## The layer -/

/-- The coefficient of the layer at the degree `d`. -/
def layerCoefficient (X H b L Q u e d : PTm n) : PTm n :=
  sel (aboveBit b L Q u d e) (recode (exponentCoefficient X H d)) qzero

ipra_subst layerCoefficient [sel, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, subst_aboveBit, subst_recode,
  subst_exponentCoefficient, subst_qzero, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- The data of the layer. -/
def layerData (X H b L Q u e : PTm n) : PTm n :=
  pairT X (pairT H (pairT b (pairT L (pairT Q (pairT u e)))))

ipra_subst layerData [subst_pairT]

private def field (x : PTm n) : Fin 7 → PTm n := pairVectorField 6 x

@[simp] private theorem subst_field {l : ℕ} (σ : Fin n → PTm l) (x : PTm n) (j : Fin 7) :
    Syn.subst σ (field x j) = field (Syn.subst σ x) j := subst_pairVectorField σ 6 x j

private theorem field_at (X H b L Q u e : PTm n) (j : Fin 7) :
    Γ ⊢[PRAAx] field (layerData X H b L Q u e) j ≐ ![X, H, b, L, Q, u, e] j :=
  pairVectorField_eq 6 ![X, H, b, L, Q, u, e] (.eqRefl _) j

private def layerBody : PTm 2 :=
  layerCoefficient (field (var 1) 0) (field (var 1) 1) (field (var 1) 2) (field (var 1) 3) (field (var 1) 4)
    (field (var 1) 5) (field (var 1) 6) (monus (field (var 1) 1) (var 0))

/-- The buffer of horizon `H` of the canonical forms of the coefficients of `X` at the degrees whose rows above
`u` are those of `e`. -/
def layerRow (X H b L Q u e : PTm n) : PTm n := sequence layerBody (succ H) (layerData X H b L Q u e)

ipra_subst layerRow [subst_sequence, subst_layerData, ConciseIPRA.PTm.subst_succ]

theorem layer_coefficient_congr {X X' H H' b b' L L' Q Q' u u' e e' d d' : PTm n} (hX : Γ ⊢[PRAAx] X ≐ X')
    (hH : Γ ⊢[PRAAx] H ≐ H') (hb : Γ ⊢[PRAAx] b ≐ b') (hL : Γ ⊢[PRAAx] L ≐ L') (hQ : Γ ⊢[PRAAx] Q ≐ Q')
    (hu : Γ ⊢[PRAAx] u ≐ u') (he : Γ ⊢[PRAAx] e ≐ e') (hd : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] layerCoefficient X H b L Q u e d ≐ layerCoefficient X' H' b' L' Q' u' e' d' := by
  ipra_congr (layerCoefficient (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [hX, hH, hb, hL, hQ, hu, he, hd] using [subst_layerCoefficient]

private theorem layer_body_at (X H b L Q u e j : PTm n) :
    Γ ⊢[PRAAx] inst2 layerBody j (layerData X H b L Q u e) ≐ layerCoefficient X H b L Q u e (monus H j) := by
  simp only [layerBody, inst2, subst_layerCoefficient, subst_field, PTm.subst_monus, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have f (j : Fin 7) := field_at (Γ := Γ) X H b L Q u e j
  exact layer_coefficient_congr (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (congrMonus (f 1) (.eqRefl j))

section Layer

variable (X H b Rc τ k L Q u e d : PTm n)

/-- A degree without a live coefficient of `X` has the coefficient zero in the layer. -/
theorem layer_of_null (h : Γ ⊢[PRAAx] recode (exponentCoefficient X H d) ≐ qzero) :
    Γ ⊢[PRAAx] layerCoefficient X H b L Q u e d ≐ qzero :=
  .orE (bit_cases aboveChecker ![b, L, Q, u, d, e]) (sel_zero Prf.hyp0) ((sel_one Prf.hyp0).eqTrans h.wk)

/-- The coefficient of the layer at every degree. -/
theorem layer_coefficient :
    Γ ⊢[PRAAx] exponentCoefficient (layerRow X H b L Q u e) H d ≐ layerCoefficient X H b L Q u e d := by
  refine .orE (lt_or_le H d) ?_ ?_
  · have out : lt H d :: Γ ⊢[PRAAx] lt H d := Prf.hyp0
    exact (exponent_outside _ H d out).eqTrans
      (layer_of_null X H b L Q u e d
        ((recode_congr (exponent_outside X H d out)).eqTrans (recode_eq _ qzero_canonical))).eqSymm
  · have hd : le d H :: Γ ⊢[PRAAx] le d H := Prf.hyp0
    have h := Order.lt_succ_of_le (Common.monus_le_self (Γ := le d H :: Γ) H d)
    exact (exponent_inside _ _ _ hd).eqTrans
      ((sequence_decode layerBody h (x := layerData X H b L Q u e)).eqTrans
        ((layer_body_at X H b L Q u e _).eqTrans
          (layer_coefficient_congr (.eqRefl X) (.eqRefl H) (.eqRefl b) (.eqRefl L) (.eqRefl Q) (.eqRefl u)
            (.eqRefl e) (Common.monus_monus_of_le hd))))

theorem layer_of_same (h : Γ ⊢[PRAAx] sameAbove b L Q u d e) :
    Γ ⊢[PRAAx] exponentCoefficient (layerRow X H b L Q u e) H d ≐ recode (exponentCoefficient X H d) :=
  (layer_coefficient X H b L Q u e d).eqTrans (sel_one ((above_bit_one b L Q u d e).iffMpr h))

theorem layer_of_different (h : Γ ⊢[PRAAx] neg (sameAbove b L Q u d e)) :
    Γ ⊢[PRAAx] exponentCoefficient (layerRow X H b L Q u e) H d ≐ qzero :=
  (layer_coefficient X H b L Q u e d).eqTrans (sel_zero ((above_bit_zero b L Q u d e).iffMpr h))

/-- A nonzero coefficient of the layer is at a live degree of `X` with the rows of `e` above `u`. -/
theorem layer_live (h : Γ ⊢[PRAAx] neg (exponentCoefficient (layerRow X H b L Q u e) H d ≐ qzero)) :
    Γ ⊢[PRAAx] sameAbove b L Q u d e ⋏ neg (recode (exponentCoefficient X H d) ≐ qzero) := by
  refine .andI (.orE (same_above_or b L Q u d e) Prf.hyp0
    (.botE _ (.impE h.wk (layer_of_different X H b L Q u e d Prf.hyp0)))) (.impI (.impE h.wk ?_))
  exact (layer_coefficient X H b L Q u e d).wk.eqTrans (layer_of_null X H b L Q u e d Prf.hyp0)

theorem layer_canonical_at : Γ ⊢[PRAAx] canonical (exponentCoefficient (layerRow X H b L Q u e) H d) :=
  canonical_congr (layer_coefficient X H b L Q u e d)
    (.orE (bit_cases aboveChecker ![b, L, Q, u, d, e]) (canonical_congr (sel_zero Prf.hyp0) qzero_canonical)
      (canonical_congr (sel_one Prf.hyp0) (recode_canonical _)))

theorem layer_canonical : Γ ⊢[PRAAx] canonicalRow (layerRow X H b L Q u e) H := by
  unfold canonicalRow
  ipra_enter [hd] using [subst_layerRow]
  exact layer_canonical_at _ _ _ _ _ _ _ (var 0)

/-! ## The conditions on the row -/

/-- At the degree `d` the digit at `pairT a k` is below `b - 1`, and it is zero for `L ≤ k`. -/
def digitBound (a : PTm n) : Fm PTm n :=
  lt (succ (dg b (pairT a k) d)) b ⋏ (le L k ⟶ dg b (pairT a k) d ≐ zero)

ipra_subst digitBound [subst_lt, subst_le, dg, pw, subst_ap2, subst_pairT, ConciseIPRA.PTm.subst_succ,
  ConciseIPRA.PTm.subst_zero]

end Layer

/-- At every live degree `d` of `X` every digit at a label `pairT a k`, `a < Q`, is below `b - 1`, and it is zero for
`L ≤ k`. -/
def digitLaw (X H b Q L : PTm n) : Fm PTm n :=
  .all (neg (recode (exponentCoefficient (Syn.shift X) (Syn.shift H) (var 0)) ≐ qzero) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift Q)) ⟶
      .all (digitBound (Syn.shift (Syn.shift (Syn.shift b))) (var 0) (Syn.shift (Syn.shift (Syn.shift L)))
        (Syn.shift (Syn.shift (var 0))) (Syn.shift (var 0)))))

ipra_subst digitLaw [subst_up_shift', subst_lt, subst_neg, subst_recode, subst_exponentCoefficient, subst_qzero,
  subst_digitBound]

theorem digit_law_at (X H b Q L d a k : PTm n) (h : Γ ⊢[PRAAx] digitLaw X H b Q L)
    (hd : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H d) ≐ qzero)) (ha : Γ ⊢[PRAAx] lt a Q) :
    Γ ⊢[PRAAx] digitBound b k L d a := by
  have row : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift Q) ⟶
      .all (digitBound (Syn.shift (Syn.shift b)) (var 0) (Syn.shift (Syn.shift L)) (Syn.shift (Syn.shift d))
        (Syn.shift (var 0)))) := by
    ipra_elim h at d with [hd] using [digitLaw, subst_neg, subst_recode, subst_exponentCoefficient, subst_qzero,
      subst_digitBound, subst_up_shift', subst_lt]
  have column : Γ ⊢[PRAAx] .all (digitBound (Syn.shift b) (var 0) (Syn.shift L) (Syn.shift d) (Syn.shift a)) := by
    ipra_elim row at a with [ha] using [subst_digitBound, subst_up_shift']
  ipra_elim column at k using [subst_digitBound]

/-- Every live degree `d` of `X` has a key of at most the key of `e`. -/
def keyTop (X H b L Q e : PTm n) : Fm PTm n :=
  .all (neg (recode (exponentCoefficient (Syn.shift X) (Syn.shift H) (var 0)) ≐ qzero) ⟶
    le (orderKey (Syn.shift b) (Syn.shift L) (Syn.shift Q) (var 0))
      (orderKey (Syn.shift b) (Syn.shift L) (Syn.shift Q) (Syn.shift e)))

ipra_subst keyTop [subst_up_shift', subst_le, subst_neg, subst_recode, subst_exponentCoefficient, subst_qzero,
  subst_orderKey]

theorem key_top_at (X H b L Q e d : PTm n) (h : Γ ⊢[PRAAx] keyTop X H b L Q e)
    (hd : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H d) ≐ qzero)) :
    Γ ⊢[PRAAx] le (orderKey b L Q d) (orderKey b L Q e) := by
  ipra_elim h at d with [hd] using [keyTop, subst_neg, subst_le, subst_recode, subst_exponentCoefficient,
    subst_qzero, subst_orderKey]

/-! ## The terms of the raising derivation -/

section Terms

variable (X H b Rc τ k L Q u e d a : PTm n)

/-- The summand of a row whose coefficient has the canonical form zero is zero. -/
private theorem raise_null (Y : PTm n)
    (h : Γ ⊢[PRAAx] recode (exponentCoefficient Y H (d + shiftOf b k a)) ≐ qzero) :
    Γ ⊢[PRAAx] raiseTerm Y H b Rc τ k d a ≐ qzero :=
  (qmul_congr (.eqRefl _) ((qmul_recode_right _ _).eqSymm.eqTrans
    ((qmul_congr (.eqRefl _) h).eqTrans (qmul_zero_right _)))).eqTrans (qmul_zero_right _)

/-- The summand of a row without the differentiated variable is zero. -/
private theorem raise_absent (Y : PTm n)
    (h : Γ ⊢[PRAAx] dg b (pairT a (succ k)) (d + shiftOf b k a) ≐ zero) :
    Γ ⊢[PRAAx] raiseTerm Y H b Rc τ k d a ≐ qzero :=
  (qmul_congr (.eqRefl _)
    ((qmul_congr ((signed_congr_parts h (.eqRefl zero)).eqTrans signed_zero) (.eqRefl _)).eqTrans
      (qmul_zero_left _))).eqTrans (qmul_zero_right _)

/-- If the degree `d + δ_a` is live and contains the variable `x_{a,k+1}`, the move up of the row `a` is
legitimate at `d`. -/
private theorem legit_of_live (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (law : Γ ⊢[PRAAx] digitLaw X H b Q L)
    (ha : Γ ⊢[PRAAx] lt a Q)
    (live : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H (d + shiftOf b k a)) ≐ qzero))
    (present : Γ ⊢[PRAAx] neg (dg b (pairT a (succ k)) (d + shiftOf b k a) ≐ zero)) :
    Γ ⊢[PRAAx] lt zero (dg b (pairT a k) d) ⋏ lt (succ (dg b (pairT a (succ k)) d)) b := by
  have free := (digit_law_at X H b Q L _ a k law live ha).andE₁
  have hlo : Γ ⊢[PRAAx] lt zero (dg b (pairT a k) d) := by
    refine .orE (lt_or_le zero (dg b (pairT a k) d)) Prf.hyp0 ?_
    have full := plus_move_borrow b (pairT a k) (pairT a (succ k)) d hb.wk (label_lt a k)
      (le_antisymm (Prf.hyp0 : le (dg b (pairT a k) d) zero :: Γ ⊢[PRAAx] _) (zero_le _))
    exact lt_irrefl b _ (lt_congr full (.eqRefl b) free.wk)
  refine .andI hlo (.orE (lt_or_eq_of_le (digit_lt b (pairT a (succ k)) d hb)) Prf.hyp0 ?_)
  exact .botE _ (.impE present.wk
    (plus_move_carry b (pairT a k) (pairT a (succ k)) d hb.wk (label_lt a k) hlo.wk Prf.hyp0))

/-- A legitimate move of a row `a ≤ u` does not change the rows above `u`. -/
private theorem moved_row (a' : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hlo : Γ ⊢[PRAAx] lt zero (dg b (pairT a k) d)) (hhi : Γ ⊢[PRAAx] lt (succ (dg b (pairT a (succ k)) d)) b)
    (hne : Γ ⊢[PRAAx] neg (a' ≐ a)) : Γ ⊢[PRAAx] sameRow b L a' (d + shiftOf b k a) d := by
  unfold sameRow
  ipra_enter [hj] with [hb, hlo, hhi, hne] using [subst_lt, subst_neg, PTm.subst_add, subst_moveShift, dg, pw,
    subst_ap2, subst_pairT, PTm.subst_pred, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact plus_move_other _ _ _ _ _ hb (label_lt _ _) hlo hhi (label_ne _ _ _ _ hne) (label_ne _ _ _ _ hne)

private theorem same_row_trans (d' e' : PTm n) (first : Γ ⊢[PRAAx] sameRow b L a d d')
    (second : Γ ⊢[PRAAx] sameRow b L a d' e') : Γ ⊢[PRAAx] sameRow b L a d e' := by
  unfold sameRow
  ipra_enter [hj] with [first, second] using [subst_sameRow, dg, pw, subst_ap2, subst_pairT]
  exact (same_row_at _ _ _ _ _ (var 0) first hj).eqTrans (same_row_at _ _ _ _ _ (var 0) second hj)

private theorem same_row_symm (d' : PTm n) (h : Γ ⊢[PRAAx] sameRow b L a d d') :
    Γ ⊢[PRAAx] sameRow b L a d' d := by
  unfold sameRow
  ipra_enter [hj] with [h] using [subst_sameRow, dg, pw, subst_ap2, subst_pairT]
  exact (same_row_at _ _ _ _ _ (var 0) h hj).eqSymm

private theorem below_ne (a' : PTm n) (ha : Γ ⊢[PRAAx] lt a (succ u)) (h : Γ ⊢[PRAAx] lt u a') :
    Γ ⊢[PRAAx] neg (a' ≐ a) :=
  Order.ne_symm (Common.ne_of_lt (lt_of_le_of_lt (Order.le_of_lt_succ ha) h))

private theorem same_up (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (ha : Γ ⊢[PRAAx] lt a (succ u))
    (hlo : Γ ⊢[PRAAx] lt zero (dg b (pairT a k) d)) (hhi : Γ ⊢[PRAAx] lt (succ (dg b (pairT a (succ k)) d)) b)
    (h : Γ ⊢[PRAAx] sameAbove b L Q u d e) : Γ ⊢[PRAAx] sameAbove b L Q u (d + shiftOf b k a) e := by
  unfold sameAbove
  ipra_enter [hr, hur] with [hb, ha, hlo, hhi, h] using [subst_sameAbove, subst_sameRow, subst_lt, PTm.subst_add,
    subst_moveShift, dg, pw, subst_ap2, subst_pairT, PTm.subst_pred, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  exact same_row_trans _ _ _ (var 0) _ _ (moved_row _ _ _ _ _ (var 0) hb hlo hhi (below_ne _ _ (var 0) ha hur))
    (same_above_at _ _ _ _ _ _ (var 0) h hr hur)

private theorem same_down (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (ha : Γ ⊢[PRAAx] lt a (succ u))
    (hlo : Γ ⊢[PRAAx] lt zero (dg b (pairT a k) d)) (hhi : Γ ⊢[PRAAx] lt (succ (dg b (pairT a (succ k)) d)) b)
    (h : Γ ⊢[PRAAx] sameAbove b L Q u (d + shiftOf b k a) e) : Γ ⊢[PRAAx] sameAbove b L Q u d e := by
  unfold sameAbove
  ipra_enter [hr, hur] with [hb, ha, hlo, hhi, h] using [subst_sameAbove, subst_sameRow, subst_lt, PTm.subst_add,
    subst_moveShift, dg, pw, subst_ap2, subst_pairT, PTm.subst_pred, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  exact same_row_trans _ _ _ (var 0) _ _
    (same_row_symm _ _ _ _ _ (moved_row _ _ _ _ _ (var 0) hb hlo hhi (below_ne _ _ (var 0) ha hur)))
    (same_above_at _ _ _ _ _ _ (var 0) h hr hur)

/-- At a degree with the rows of `e` above `u`, the summand of a row `a ≤ u` for the layer is the summand for
`X`. -/
private theorem low_term (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (law : Γ ⊢[PRAAx] digitLaw X H b Q L)
    (hu : Γ ⊢[PRAAx] lt u Q) (ha : Γ ⊢[PRAAx] lt a (succ u)) (h : Γ ⊢[PRAAx] sameAbove b L Q u d e) :
    Γ ⊢[PRAAx] raiseTerm (layerRow X H b L Q u e) H b Rc τ k d a ≐ raiseTerm X H b Rc τ k d a := by
  let z := d + shiftOf b k a
  have haQ : Γ ⊢[PRAAx] lt a Q := lt_of_le_of_lt (Order.le_of_lt_succ ha) hu
  refine .orE (eq_or_ne (recode (exponentCoefficient X H z)) qzero) ?_ ?_
  · have null : (recode (exponentCoefficient X H z) ≐ qzero) :: Γ ⊢[PRAAx]
        recode (exponentCoefficient X H z) ≐ qzero := Prf.hyp0
    have layerNull := (recode_congr ((layer_coefficient X H b L Q u e z).eqTrans
      (layer_of_null X H b L Q u e z null))).eqTrans (recode_eq _ qzero_canonical)
    exact (raise_null H b Rc τ k d a _ layerNull).eqTrans (raise_null H b Rc τ k d a X null).eqSymm
  · have live : neg (recode (exponentCoefficient X H z) ≐ qzero) :: Γ ⊢[PRAAx]
        neg (recode (exponentCoefficient X H z) ≐ qzero) := Prf.hyp0
    refine .orE (eq_or_ne (dg b (pairT a (succ k)) z) zero) ?_ ?_
    · exact (raise_absent H b Rc τ k d a _ Prf.hyp0).eqTrans (raise_absent H b Rc τ k d a X Prf.hyp0).eqSymm
    · have legit := legit_of_live X H b k L Q d a hb.wk.wk law.wk.wk haQ.wk.wk live.wk Prf.hyp0
      have same := layer_of_same X H b L Q u e z
        (same_up b k L Q u e d a hb.wk.wk ha.wk.wk legit.andE₁ legit.andE₂ h.wk.wk)
      exact qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) same).eqTrans (qmul_recode_right _ _))

/-- At a degree with the rows of `e` above `u`, the summand of a row above `u` is zero, because it reads `X` at a
degree with a larger key. -/
private theorem high_term (hb : Γ ⊢[PRAAx] le two b) (law : Γ ⊢[PRAAx] digitLaw X H b Q L)
    (top : Γ ⊢[PRAAx] keyTop X H b L Q e) (haQ : Γ ⊢[PRAAx] lt a Q) (ha : Γ ⊢[PRAAx] lt u a)
    (h : Γ ⊢[PRAAx] sameAbove b L Q u d e) : Γ ⊢[PRAAx] raiseTerm X H b Rc τ k d a ≐ qzero := by
  let z := d + shiftOf b k a
  have hb1 : Γ ⊢[PRAAx] b ≐ succ (pred b) := Common.pos_of_two_le hb
  refine .orE (eq_or_ne (recode (exponentCoefficient X H z)) qzero) (raise_null H b Rc τ k d a X Prf.hyp0) ?_
  have live : neg (recode (exponentCoefficient X H z) ≐ qzero) :: Γ ⊢[PRAAx]
      neg (recode (exponentCoefficient X H z) ≐ qzero) := Prf.hyp0
  refine .orE (eq_or_ne (dg b (pairT a (succ k)) z) zero) (raise_absent H b Rc τ k d a X Prf.hyp0) ?_
  have present : neg (dg b (pairT a (succ k)) z ≐ zero) :: neg (recode (exponentCoefficient X H z) ≐ qzero) :: Γ
      ⊢[PRAAx] neg (dg b (pairT a (succ k)) z ≐ zero) := Prf.hyp0
  have legit := legit_of_live X H b k L Q d a hb1.wk.wk law.wk.wk haQ.wk.wk live.wk present
  have column : neg (dg b (pairT a (succ k)) z ≐ zero) :: neg (recode (exponentCoefficient X H z) ≐ qzero) :: Γ
      ⊢[PRAAx] lt (succ k) L := by
    refine .orE (lt_or_le (succ k) L) Prf.hyp0 ?_
    exact .botE _ (.impE present.wk (.impE
      (digit_law_at X H b Q L z a (succ k) law.wk.wk.wk live.wk.wk haQ.wk.wk.wk).andE₂ Prf.hyp0))
  exact lt_irrefl _ _ (lt_of_lt_of_le
    (key_above_of_move b L Q u d e a k hb.wk.wk haQ.wk.wk ha.wk.wk column h.wk.wk legit.andE₁ legit.andE₂)
    (key_top_at X H b L Q e z top.wk.wk live.wk))

/-- At a degree whose rows above `u` are not those of `e`, the summands for the layer are zero. -/
private theorem outside_term (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (law : Γ ⊢[PRAAx] digitLaw X H b Q L)
    (hu : Γ ⊢[PRAAx] lt u Q) (ha : Γ ⊢[PRAAx] lt a (succ u)) (h : Γ ⊢[PRAAx] neg (sameAbove b L Q u d e)) :
    Γ ⊢[PRAAx] raiseTerm (layerRow X H b L Q u e) H b Rc τ k d a ≐ qzero := by
  let z := d + shiftOf b k a
  have haQ : Γ ⊢[PRAAx] lt a Q := lt_of_le_of_lt (Order.le_of_lt_succ ha) hu
  refine .orE (eq_or_ne (exponentCoefficient (layerRow X H b L Q u e) H z) qzero)
    (raise_null H b Rc τ k d a _ ((recode_congr Prf.hyp0).eqTrans (recode_eq _ qzero_canonical))) ?_
  have live := layer_live X H b L Q u e z
    (Prf.hyp0 : neg (exponentCoefficient (layerRow X H b L Q u e) H z ≐ qzero) :: Γ ⊢[PRAAx] _)
  refine .orE (eq_or_ne (dg b (pairT a (succ k)) z) zero) (raise_absent H b Rc τ k d a _ Prf.hyp0) ?_
  have legit := legit_of_live X H b k L Q d a hb.wk.wk law.wk.wk haQ.wk.wk live.andE₂.wk Prf.hyp0
  exact .botE _ (.impE h.wk.wk
    (same_down b k L Q u e d a hb.wk.wk ha.wk.wk legit.andE₁ legit.andE₂ live.andE₁.wk))

end Terms

/-! ## The layer is killed by the derivation over the rows up to `u` -/

section Killed

variable (X H b Rc τ k L Q u e : PTm n)

private theorem read_term (Y d a : PTm n) :
    Γ ⊢[PRAAx] inst2 (raisingBody colourBody labelBody shiftBody) a (raisingData Y H b (columnData b Rc τ k) d) ≐
      raiseTerm Y H b Rc τ k d a :=
  (raising_body_at colourBody labelBody shiftBody Y H b (columnData b Rc τ k) d a).eqTrans
    (raising_term_explicit Y H b Rc τ k d a)

private theorem low_sum (d : PTm n) (hb : Γ ⊢[PRAAx] le two b) (law : Γ ⊢[PRAAx] digitLaw X H b Q L)
    (top : Γ ⊢[PRAAx] keyTop X H b L Q e) (hu : Γ ⊢[PRAAx] lt u Q)
    (killed : Γ ⊢[PRAAx] rowVanishes (columnDerived X H b Rc τ k Q) H)
    (h : Γ ⊢[PRAAx] sameAbove b L Q u d e) :
    Γ ⊢[PRAAx] raisingSum colourBody labelBody shiftBody X H b (columnData b Rc τ k) (succ u) d ≐ qzero := by
  let f : PTm 2 := raisingBody colourBody labelBody shiftBody
  let x := raisingData X H b (columnData b Rc τ k) d
  have total : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum f Q x ≐ qzero :=
    (derived_row_coefficient colourBody labelBody shiftBody X H b (columnData b Rc τ k) Q d).eqSymm.eqTrans
      (vanishes_at _ H d killed)
  have tail : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (offB f) (monus Q (succ u)) (pairT (succ u) x) ≐ qzero := by
    refine sum_zero_of_terms _ _ _ ?_
    unfold zeroTerms
    ipra_enter [hi] with [hb, law, top, hu, h] using [x, subst_digitLaw, subst_keyTop, subst_sameAbove,
      subst_raisingData, subst_columnData, subst_lt, subst_le, subst_pairT, PTm.subst_monus, two, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact (inst2_offB_pair f (var 0) _ _).eqTrans ((read_term _ _ _ _ _ _ _ _).eqTrans
      (high_term _ _ _ _ _ _ _ _ _ _ _ _ hb law top
        (le_congr (add_succ _ _) (eq_add_of_le hu).eqSymm (add_le_add_left _ hi)) (le_add_right _ _) h))
  have split : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum f Q x ≐
      qadd (GaussianRationalFiniteSum.sum f (succ u) x)
        (GaussianRationalFiniteSum.sum (offB f) (monus Q (succ u)) (pairT (succ u) x)) := by
    refine Prf.eqTrans ?_ (GaussianRationalMatrixFiniteSums.sum_split f (succ u) (monus Q (succ u)) x)
    ipra_congr (GaussianRationalFiniteSum.sum f (var 0) (var 1) : PTm 2) with [eq_add_of_le hu, .eqRefl x]
      using [GaussianRationalFiniteSum.subst_sum]
  exact ((split.eqTrans (qadd_congr (.eqRefl _) tail)).eqTrans
    (GaussianReciprocalHorner.qadd_zero_right _ (GaussianRationalFiniteSum.sum_canonical _ _ _))).eqSymm.eqTrans total

private theorem layer_killed_at (d : PTm n) (hb : Γ ⊢[PRAAx] le two b) (law : Γ ⊢[PRAAx] digitLaw X H b Q L)
    (top : Γ ⊢[PRAAx] keyTop X H b L Q e) (hu : Γ ⊢[PRAAx] lt u Q)
    (killed : Γ ⊢[PRAAx] rowVanishes (columnDerived X H b Rc τ k Q) H) :
    Γ ⊢[PRAAx] exponentCoefficient (columnDerived (layerRow X H b L Q u e) H b Rc τ k (succ u)) H d ≐ qzero := by
  refine (derived_row_coefficient colourBody labelBody shiftBody _ H b (columnData b Rc τ k) (succ u) d).eqTrans ?_
  have hb1 : Γ ⊢[PRAAx] b ≐ succ (pred b) := Common.pos_of_two_le hb
  refine .orE (same_above_or b L Q u d e) (branch_of_imp ?_) (branch_of_imp ?_)
  · refine .impI ?_
    have h : sameAbove b L Q u d e :: Γ ⊢[PRAAx] sameAbove b L Q u d e := Prf.hyp0
    refine Prf.eqTrans ?_ (low_sum X H b Rc τ k L Q u e d hb.wk law.wk top.wk hu.wk killed.wk h)
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    have hb' := hb1.wk (ψ := sameAbove b L Q u d e)
    have law' := law.wk (ψ := sameAbove b L Q u d e)
    have hu' := hu.wk (ψ := sameAbove b L Q u d e)
    unfold termsEqual
    ipra_enter [ha] with [hb', law', hu', h] using [subst_digitLaw, subst_sameAbove, subst_raisingData,
      subst_columnData, subst_layerRow, subst_lt, PTm.subst_pred, ConciseIPRA.PTm.subst_succ]
    exact (read_term _ _ _ _ _ _ _ (var 0)).eqTrans
      ((low_term _ _ _ _ _ _ _ _ _ _ _ (var 0) hb' law' hu' ha h).eqTrans (read_term _ _ _ _ _ _ _ (var 0)).eqSymm)
  · refine .impI (sum_zero_of_terms _ _ _ ?_)
    have h : neg (sameAbove b L Q u d e) :: Γ ⊢[PRAAx] neg (sameAbove b L Q u d e) := Prf.hyp0
    have hb' := hb1.wk (ψ := neg (sameAbove b L Q u d e))
    have law' := law.wk (ψ := neg (sameAbove b L Q u d e))
    have hu' := hu.wk (ψ := neg (sameAbove b L Q u d e))
    unfold zeroTerms
    ipra_enter [ha] with [hb', law', hu', h] using [subst_digitLaw, subst_sameAbove, subst_raisingData,
      subst_columnData, subst_layerRow, subst_lt, subst_neg, PTm.subst_pred, ConciseIPRA.PTm.subst_succ]
    exact (read_term _ _ _ _ _ _ _ (var 0)).eqTrans
      (outside_term _ _ _ _ _ _ _ _ _ _ _ (var 0) hb' law' hu' ha h)

/-- The raising derivation of the colour `τ` and the column `k` over the rows up to `u` kills the layer of the
degree `e`, if the derivation over the rows below `Q` kills `X` and `e` has the largest key. -/
theorem layer_killed (hb : Γ ⊢[PRAAx] le two b) (law : Γ ⊢[PRAAx] digitLaw X H b Q L)
    (top : Γ ⊢[PRAAx] keyTop X H b L Q e) (hu : Γ ⊢[PRAAx] lt u Q)
    (killed : Γ ⊢[PRAAx] rowVanishes (columnDerived X H b Rc τ k Q) H) :
    Γ ⊢[PRAAx] rowVanishes (columnDerived (layerRow X H b L Q u e) H b Rc τ k (succ u)) H := by
  unfold rowVanishes
  ipra_enter [hd] with [hb, law, top, hu, killed] using [subst_digitLaw, subst_keyTop, subst_rowVanishes,
    subst_columnDerived, subst_layerRow, subst_lt, subst_le, two, one, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  exact layer_killed_at _ _ _ _ _ _ _ _ _ _ (var 0) hb law top hu killed

/-! ## The weights and the last row of the layer -/

/-- Two live degrees with the same rows above `u` and the same multiplicity over the rows below `Q` have the same
multiplicity over the rows up to `u`. -/
theorem low_weight (j d : PTm n) (law : Γ ⊢[PRAAx] digitLaw X H b Q L) (hu : Γ ⊢[PRAAx] lt u Q)
    (same : Γ ⊢[PRAAx] sameAbove b L Q u d e)
    (hd : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H d) ≐ qzero))
    (he : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H e) ≐ qzero))
    (weight : Γ ⊢[PRAAx] colourDigits b Rc τ j Q d ≐ colourDigits b Rc τ j Q e) :
    Γ ⊢[PRAAx] colourDigits b Rc τ j (succ u) d ≐ colourDigits b Rc τ j (succ u) e := by
  have tail : Γ ⊢[PRAAx] tailAgree digitBody (digitData b Rc τ j d) (digitData b Rc τ j e) Q (succ u) := by
    unfold tailAgree
    ipra_enter [ha, hua] with [law, same, hd, he] using [subst_digitLaw, subst_sameAbove, subst_neg, subst_recode,
      subst_exponentCoefficient, subst_qzero, subst_digitData, ConciseIPRA.PTm.subst_succ]
    refine (digit_body_at _ _ _ _ _ (var 0)).eqTrans (Prf.eqTrans (congrMul (.eqRefl _) ?_)
      (digit_body_at _ _ _ _ _ (var 0)).eqSymm)
    refine .orE (lt_or_le (Syn.subst (fun i => var i.succ) j) (Syn.subst (fun i => var i.succ) L)) ?_ ?_
    · exact same_row_at _ _ _ _ _ _ (same_above_at _ _ _ _ _ _ (var 0) same ha hua).wk Prf.hyp0
    · exact (Prf.impE (digit_law_at _ _ _ _ _ _ (var 0) _ law hd ha).andE₂.wk Prf.hyp0).eqTrans
        (Prf.impE (digit_law_at _ _ _ _ _ _ (var 0) _ law he ha).andE₂.wk Prf.hyp0).eqSymm
  have sums : Γ ⊢[PRAAx] colourDigits b Rc τ j Q d + colourDigits b Rc τ j (succ u) e ≐
      colourDigits b Rc τ j Q e + colourDigits b Rc τ j (succ u) d := sum_same_tail digitBody _ _ Q (succ u) hu tail
  refine add_right_cancel (c := colourDigits b Rc τ j Q e) ?_
  ipra_lc -natEq sums + natEq weight

private theorem layer_level_at (w w' d : PTm n) (law : Γ ⊢[PRAAx] digitLaw X H b Q L) (hu : Γ ⊢[PRAAx] lt u Q)
    (hw : Γ ⊢[PRAAx] weightAt X H b Rc τ k Q w) (hw' : Γ ⊢[PRAAx] weightAt X H b Rc τ (succ k) Q w')
    (he : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H e) ≐ qzero))
    (hx : Γ ⊢[PRAAx] neg (exponentCoefficient (layerRow X H b L Q u e) H d ≐ qzero)) :
    Γ ⊢[PRAAx] (colourDigits b Rc τ k (succ u) d + zero ≐ colourDigits b Rc τ k (succ u) e) ⋏
      (colourDigits b Rc τ (succ k) (succ u) d ≐ colourDigits b Rc τ (succ k) (succ u) e + zero) := by
  have live := layer_live X H b L Q u e d hx
  have inside (x : PTm n) (h : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H x) ≐ qzero)) :
      Γ ⊢[PRAAx] lt x (succ H) :=
    .orE (lt_or_le H x) (.botE _ (.impE h.wk ((recode_congr (exponent_outside X H x Prf.hyp0)).eqTrans
      (recode_eq _ qzero_canonical)))) (Order.lt_succ_of_le Prf.hyp0)
  have first := low_weight X H b Rc τ L Q u e k d law hu live.andE₁ live.andE₂ he
    ((weight_at X H b Rc τ k Q w d hw (inside d live.andE₂) live.andE₂).eqTrans
      (weight_at X H b Rc τ k Q w e hw (inside e he) he).eqSymm)
  have second := low_weight X H b Rc τ L Q u e (succ k) d law hu live.andE₁ live.andE₂ he
    ((weight_at X H b Rc τ (succ k) Q w' d hw' (inside d live.andE₂) live.andE₂).eqTrans
      (weight_at X H b Rc τ (succ k) Q w' e hw' (inside e he) he).eqSymm)
  exact .andI ((add_zero _).eqTrans first) (second.eqTrans (add_zero _).eqSymm)

/-- The layer of a live degree `e` has the weights of the rows up to `u` of `e`. -/
theorem layer_leveled (w w' : PTm n) (law : Γ ⊢[PRAAx] digitLaw X H b Q L) (hu : Γ ⊢[PRAAx] lt u Q)
    (hw : Γ ⊢[PRAAx] weightAt X H b Rc τ k Q w) (hw' : Γ ⊢[PRAAx] weightAt X H b Rc τ (succ k) Q w')
    (he : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H e) ≐ qzero)) :
    Γ ⊢[PRAAx] leveled (layerRow X H b L Q u e) H b Rc τ k (succ u) zero (colourDigits b Rc τ k (succ u) e)
      (colourDigits b Rc τ (succ k) (succ u) e) := by
  unfold leveled
  ipra_enter [hd, hx] with [law, hu, hw, hw', he] using [subst_digitLaw, subst_weightAt, subst_layerRow, subst_lt,
    subst_neg, subst_recode, subst_exponentCoefficient, subst_qzero, subst_colourDigits,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact layer_level_at _ _ _ _ _ _ _ _ _ _ _ _ (var 0) law hu hw hw' he hx

private theorem layer_row_at (d : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hu : Γ ⊢[PRAAx] lt u Q)
    (top : Γ ⊢[PRAAx] keyTop X H b L Q e)
    (hx : Γ ⊢[PRAAx] neg (exponentCoefficient (layerRow X H b L Q u e) H d ≐ qzero)) :
    Γ ⊢[PRAAx] le (rowCode b L u d + zero) (rowCode b L u e) := by
  have live := layer_live X H b L Q u e d hx
  exact le_congr (add_zero _).eqSymm (.eqRefl _)
    (row_code_le_of_key b L Q u d e hb hu live.andE₁ (key_top_at X H b L Q e d top live.andE₂))

/-- The row `u` of the degrees of the layer is at most the row `u` of `e`. -/
theorem layer_row_bounded (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hu : Γ ⊢[PRAAx] lt u Q)
    (top : Γ ⊢[PRAAx] keyTop X H b L Q e) :
    Γ ⊢[PRAAx] rowBounded (layerRow X H b L Q u e) H b L u zero (rowCode b L u e) := by
  unfold rowBounded
  ipra_enter [hd, hx] with [hb, hu, top] using [subst_keyTop, subst_layerRow, subst_lt, subst_neg,
    subst_exponentCoefficient, subst_qzero, subst_rowCode, PTm.subst_pred, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  exact layer_row_at _ _ _ _ _ _ _ (var 0) hb hu top hx

end Killed

/-! ## The interlacing bounds -/

private theorem same_above_refl (b L Q u e : PTm n) : Γ ⊢[PRAAx] sameAbove b L Q u e e := by
  unfold sameAbove sameRow
  ipra_enter [ha, hu, hk]
  exact .eqRefl _

/-- The multiplicity over a prefix of the rows is at most the multiplicity over all rows. -/
theorem colour_digits_mono (b Rc τ j J Q e : PTm n) (h : Γ ⊢[PRAAx] le J Q) :
    Γ ⊢[PRAAx] le (colourDigits b Rc τ j J e) (colourDigits b Rc τ j Q e) :=
  le_congr (.eqRefl _) ((congrAp2 (sumF digitBody) (eq_add_of_le h) (.eqRefl _)).eqTrans
    (sum_split digitBody J (monus Q J) _)).eqSymm (le_add_right _ _)

/-- A digit of `e ≤ H` at a label of a column above `H` is zero. -/
theorem digit_beyond (b H e a k : PTm n) (hb : Γ ⊢[PRAAx] le two b) (he : Γ ⊢[PRAAx] lt e (succ H))
    (hk : Γ ⊢[PRAAx] lt H k) : Γ ⊢[PRAAx] dg b (pairT a k) e ≐ zero := by
  have square (x : PTm n) : Γ ⊢[PRAAx] le x (x * x) :=
    .orE (zero_or_succ x) (Common.le_of_eq_zero Prf.hyp0)
      (le_congr (Common.mul_one_right x) (.eqRefl _)
        (mul_le_mul_left x (le_congr (.eqRefl _) Prf.hyp0.eqSymm (Common.one_le_succ _))))
  have label : Γ ⊢[PRAAx] le k (pairT a k) :=
    le_trans (le_add_left k a) (le_trans (square (a + k)) (le_add_right _ a))
  have small : Γ ⊢[PRAAx] lt e (pw b (pairT a k)) :=
    lt_of_le_of_lt (le_trans (Order.le_of_lt_succ he) (le_trans (le_of_lt hk) label))
      (Valuation.lt_pw hb (pairT a k))
  exact (congrAp2 remF (Division.div_mod_of_lt (Common.pos_pw (Common.pos_of_two_le hb) _) small).andE₁
    (.eqRefl b)).eqTrans (rem_zero b)

/-- The interlacing bounds at the leading degree. Let `X` satisfy the digit conditions and condition (R) for the
rows below `Q`, with constant weights `w`, `w'` of the colour of the row `u < Q` in the columns `k`, `k + 1`,
`w + w' + 1 < b`, and let `e` be a live degree with the largest key. Then the digit of `e` at `pairT u k` plus the
multiplicity of the column `k + 1` in the rows up to `u` is at most the multiplicity of the column `k`. -/
theorem leading_interlacing (X H b Rc k L Q u e w w' : PTm n) (hb : Γ ⊢[PRAAx] le two b)
    (law : Γ ⊢[PRAAx] digitLaw X H b Q L) (raised : Γ ⊢[PRAAx] raisedClass X H b Rc Q)
    (hw : Γ ⊢[PRAAx] weightAt X H b Rc (entry Rc u) k Q w)
    (hw' : Γ ⊢[PRAAx] weightAt X H b Rc (entry Rc u) (succ k) Q w') (room : Γ ⊢[PRAAx] lt (succ (w + w')) b)
    (top : Γ ⊢[PRAAx] keyTop X H b L Q e) (hu : Γ ⊢[PRAAx] lt u Q)
    (he : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H e) ≐ qzero)) :
    Γ ⊢[PRAAx] le (dg b (pairT u k) e + colourDigits b Rc (entry Rc u) (succ k) (succ u) e)
      (colourDigits b Rc (entry Rc u) k (succ u) e) := by
  let τ := entry Rc u
  have hb1 : Γ ⊢[PRAAx] b ≐ succ (pred b) := Common.pos_of_two_le hb
  have inside : Γ ⊢[PRAAx] lt e (succ H) :=
    .orE (lt_or_le H e) (.botE _ (.impE he.wk ((recode_congr (exponent_outside X H e Prf.hyp0)).eqTrans
      (recode_eq _ qzero_canonical)))) (Order.lt_succ_of_le Prf.hyp0)
  have digit := digit_le_colour_digits (Γ := Γ) b Rc τ k (succ u) e u (le_refl (succ u)) (.eqRefl _)
  refine .orE (lt_or_le (succ k) L) ?_ ?_
  · have hk : lt (succ k) L :: Γ ⊢[PRAAx] lt (succ k) L := Prf.hyp0
    refine .orE (lt_or_le H k) ?_ ?_
    · have far : lt H k :: lt (succ k) L :: Γ ⊢[PRAAx] lt H k := Prf.hyp0
      have none : lt H k :: lt (succ k) L :: Γ ⊢[PRAAx]
          colourDigits b Rc τ (succ k) (succ u) e ≐ zero := by
        have hb' : lt H k :: lt (succ k) L :: Γ ⊢[PRAAx] le two b := hb.wk.wk
        have inside' : lt H k :: lt (succ k) L :: Γ ⊢[PRAAx] lt e (succ H) := inside.wk.wk
        refine sum_zero_of_bounded _ _ _ ?_
        ipra_enter [ha] with [hb', inside', far] using [subst_digitData, subst_lt, subst_le, two, one,
          ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
        exact (digit_body_at _ _ _ _ _ (var 0)).eqTrans
          ((congrMul (.eqRefl _) (digit_beyond _ _ _ (var 0) _ hb' inside'
            (le_trans far (le_succ_self _)))).eqTrans (mul_zero _))
      exact le_congr ((congrAdd (.eqRefl _) none).eqTrans (add_zero _)).eqSymm (.eqRefl _) digit.wk.wk
    · have near : le k H :: lt (succ k) L :: Γ ⊢[PRAAx] lt k (succ H) := Order.lt_succ_of_le Prf.hyp0
      have killed := raised_class_at X H b Rc Q u k raised.wk.wk hu.wk.wk near
      have weight (j v : PTm n) (h : Γ ⊢[PRAAx] weightAt X H b Rc τ j Q v) :
          Γ ⊢[PRAAx] le (colourDigits b Rc τ j (succ u) e) v :=
        le_congr (.eqRefl _) (weight_at X H b Rc τ j Q v e h inside he) (colour_digits_mono b Rc τ j (succ u) Q e hu)
      have room' : Γ ⊢[PRAAx] lt (succ (colourDigits b Rc τ k (succ u) e +
          colourDigits b Rc τ (succ k) (succ u) e)) b :=
        lt_of_le_of_lt (Common.succ_le_succ (Common.add_le_add (weight k w hw) (weight (succ k) w' hw'))) room
      have live : Γ ⊢[PRAAx] neg (exponentCoefficient (layerRow X H b L Q u e) H e ≐ qzero) :=
        .impI (.impE he.wk ((layer_of_same X H b L Q u e e (same_above_refl b L Q u e)).wk.eqSymm.eqTrans Prf.hyp0))
      exact interlacing_bound (layerRow X H b L Q u e) H b Rc τ k (succ u) L u e _ _ hb.wk.wk room'.wk.wk
        (layer_canonical X H b L Q u e) (layer_leveled X H b Rc τ k L Q u e w w' law hu hw hw' he).wk.wk
        (layer_killed X H b Rc τ k L Q u e hb.wk.wk law.wk.wk top.wk.wk hu.wk.wk killed) hk.wk (le_refl (succ u))
        (.eqRefl _) (layer_row_bounded X H b L Q u e hb1 hu top).wk.wk live.wk.wk
  · have wide : le L (succ k) :: Γ ⊢[PRAAx] le L (succ k) := Prf.hyp0
    have none : le L (succ k) :: Γ ⊢[PRAAx] colourDigits b Rc τ (succ k) (succ u) e ≐ zero := by
      have law' := law.wk (ψ := le L (succ k))
      have he' := he.wk (ψ := le L (succ k))
      have hu' := hu.wk (ψ := le L (succ k))
      refine sum_zero_of_bounded _ _ _ ?_
      ipra_enter [ha] with [law', he', hu', wide] using [subst_digitLaw, subst_digitData, subst_lt, subst_le,
        subst_neg, subst_recode, subst_exponentCoefficient, subst_qzero, ConciseIPRA.PTm.subst_succ]
      exact (digit_body_at _ _ _ _ _ (var 0)).eqTrans
        ((congrMul (.eqRefl _) (Prf.impE (digit_law_at _ _ _ _ _ _ (var 0) _ law' he'
          (lt_of_le_of_lt (Order.le_of_lt_succ ha) hu')).andE₂ wide)).eqTrans (mul_zero _))
    exact le_congr ((congrAdd (.eqRefl _) none).eqTrans (add_zero _)).eqSymm (.eqRefl _) digit.wk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueLayer
