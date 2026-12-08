import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyRowBounds

/-!
# The seed of the family table: fillings of height zero

Stage zero of the family table has one member, the empty filling, in the cell of the height ordinal
zero, and no member in any other cell. All heights decoded from the ordinal zero are zero, and the
polynomial of a filling whose columns all have height zero is the constant one.

Statements, for arbitrary terms in an arbitrary context:

* `zero_minor_coefficient`: the coefficient of degree zero of the minor of a `0 × 0` label matrix
  is one, at every radix;
* `zero_height_horizon`, `zero_height_coefficient`: if the first `d` columns of a filling `F` have
  height zero (`zeroHeights F d`), then `fillingHorizon F b d` is zero and the coefficient of degree
  zero of `fillingPolynomial F b d` is one, at every radix `b`;
* `seed_height_zero`: the heights decoded from the height ordinal zero are zero;
* `seed_member`: a member of a cell at stage zero is the member zero of the cell zero.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotSeed

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (sign_even one_mul_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalDegreeConvolution (degreeConvolution degreeTerm)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_inside data)
open LeanProofs.IPRA.Analysis.GaussianRationalMonicReduction (singleton_lookup)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qone subst_qone qone_canonical qmul_congr)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit count count_zero parity_zero)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open TerminalFillingPolynomialMinor
  (polynomialMinor signedWordsAtDegree subst_signedWordsAtDegree signedBody signed_body_at
    signed_term_at_matching_degree term_address_zero computed_minor_coefficient_at_degree)
open TerminalFillingPolynomialProduct
  (fillingPolynomial subst_fillingPolynomial fillingHorizon subst_fillingHorizon filling_horizon_succ
    filling_coefficient_succ empty_filling_horizon)
open TerminalSourceFamilyRowBounds (tableRowHeight)
open TerminalSourceFamilyTable (tableSize columns familyAt family_at_zero seed_cell_length)
open TerminalSourceHeightWords (heightRadix decoded_height_at)

open private fold_zero coefficients degree from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialProduct
open private degreeBody degree_body_at term_inside from
  IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalDegreeConvolution

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The minor of an empty label matrix -/

/-- The coefficient of degree zero of the minor of a `0 × 0` label matrix is one. -/
theorem zero_minor_coefficient (E b m : PTm n) (hm : Γ ⊢[PRAAx] m ≐ zero) :
    Γ ⊢[PRAAx] exponentCoefficient (polynomialMinor E b m (TerminalFillingPolynomialMinor.horizon E b m))
      (m * TerminalFillingPolynomialMinor.horizon E b m) zero ≐ qone := by
  have read := (exponent_inside (Γ := Γ) (polynomialMinor E b m (TerminalFillingPolynomialMinor.horizon E b m))
    (m * TerminalFillingPolynomialMinor.horizon E b m) zero (zero_le _)).eqTrans
      (computed_minor_coefficient_at_degree E b m zero (zero_le _))
  have empty : Γ ⊢[PRAAx] signedWordsAtDegree E b m zero ≐ signedWordsAtDegree E b zero zero := by
    ipra_congr (signedWordsAtDegree (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl E, .eqRefl b, hm, .eqRefl zero] using [subst_signedWordsAtDegree]
  have term : Γ ⊢[PRAAx] inst2 signedBody zero (pairT E (pairT b (pairT zero zero))) ≐ qone :=
    (signed_body_at E b zero zero zero).eqTrans
      ((signed_term_at_matching_degree E b zero zero zero (term_address_zero E b zero (wordCode zero zero))).eqTrans
        (sign_even zero (wordCode zero zero) (parity_zero _)))
  have one : Γ ⊢[PRAAx] signedWordsAtDegree E b zero zero ≐ qone := by
    unfold signedWordsAtDegree
    exact (GaussianRationalFiniteSum.sum_index_congr signedBody (count_zero (Γ := Γ)) (.eqRefl _)).eqTrans
      (GaussianRationalFiniteSum.sum_singleton signedBody _ term qone_canonical)
  exact read.eqTrans (empty.eqTrans one)

/-! ## Fillings of height zero -/

/-- The first `d` columns of the filling `F` have height zero. -/
def zeroHeights (F d : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶ sndT (entry (Syn.shift F) (var 0)) ≐ zero)

ipra_subst zeroHeights [subst_up_shift', subst_lt, subst_entry, subst_sndT, ConciseIPRA.PTm.subst_zero]

theorem zero_heights_at (F d j : PTm n) (h : Γ ⊢[PRAAx] zeroHeights F d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] sndT (entry F j) ≐ zero := by
  ipra_elim h at j with [hj] using [zeroHeights]

private theorem zero_step (F b d : PTm n) (hcol : Γ ⊢[PRAAx] sndT (entry F d) ≐ zero)
    (hH : Γ ⊢[PRAAx] fillingHorizon F b d ≐ zero)
    (hC : Γ ⊢[PRAAx] exponentCoefficient (fillingPolynomial F b d) (fillingHorizon F b d) zero ≐ qone) :
    Γ ⊢[PRAAx] (fillingHorizon F b (succ d) ≐ zero) ⋏
      (exponentCoefficient (fillingPolynomial F b (succ d)) (fillingHorizon F b (succ d)) zero ≐ qone) := by
  let P := fillingPolynomial F b d
  let Q := coefficients (entry F d) b
  let N := fillingHorizon F b d
  let M := degree (entry F d) b
  have flat : Γ ⊢[PRAAx] M ≐ zero := (congrMul hcol (.eqRefl _)).eqTrans (zero_mul _)
  have horizonZero : Γ ⊢[PRAAx] fillingHorizon F b (succ d) ≐ zero :=
    (filling_horizon_succ F b d).eqTrans ((congrAdd hH flat).eqTrans (add_zero zero))
  have left : Γ ⊢[PRAAx] entry P (monus N zero) ≐ qone := (exponent_inside P N zero (zero_le N)).eqSymm.eqTrans hC
  have index : Γ ⊢[PRAAx] exponentCoefficient Q M (monus zero zero) ≐ exponentCoefficient Q M zero := by
    ipra_congr (exponentCoefficient (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl Q, .eqRefl M, monus_zero zero] using [subst_exponentCoefficient]
  have right : Γ ⊢[PRAAx] exponentCoefficient Q M (monus zero zero) ≐ qone :=
    index.eqTrans (zero_minor_coefficient (fstT (entry F d)) b (sndT (entry F d)) hcol)
  have term : Γ ⊢[PRAAx] inst2 degreeBody zero (data P Q N M zero) ≐ qone :=
    (degree_body_at P Q N M zero zero).eqTrans ((term_inside P Q N M zero zero (le_refl zero)).eqTrans
      ((qmul_congr left right).eqTrans (one_mul_canonical qone qone_canonical)))
  have convolution : Γ ⊢[PRAAx] degreeConvolution P Q N M zero ≐ qone := by
    unfold degreeConvolution
    exact (GaussianRationalFiniteSum.sum_index_congr degreeBody (congrSucc hH) (.eqRefl _)).eqTrans
      (GaussianRationalFiniteSum.sum_singleton degreeBody _ term qone_canonical)
  exact horizonZero.andI ((filling_coefficient_succ F b d zero (zero_le _)).eqTrans convolution)

private theorem zero_height_law (F b d : PTm n) (flat : Γ ⊢[PRAAx] zeroHeights F d) :
    Γ ⊢[PRAAx] (fillingHorizon F b d ≐ zero) ⋏
      (exponentCoefficient (fillingPolynomial F b d) (fillingHorizon F b d) zero ≐ qone) := by
  ipra_qfind_upto d with ((fillingHorizon (Syn.shift F) (Syn.shift b) (var 0) ≐ zero) ⋏
      (exponentCoefficient (fillingPolynomial (Syn.shift F) (Syn.shift b) (var 0))
        (fillingHorizon (Syn.shift F) (Syn.shift b) (var 0)) zero ≐ qone))
    (⟨trivial, trivial⟩) [subst_fillingHorizon, subst_fillingPolynomial, subst_exponentCoefficient, subst_qone]
  · exact (empty_filling_horizon F b).andI ((exponent_inside _ _ zero (zero_le _)).eqTrans
      ((entry_congr (fold_zero F b) ((congrMonus (empty_filling_horizon F b) (.eqRefl zero)).eqTrans
        (monus_zero zero))).eqTrans (singleton_lookup qone)))
  · ipra_step [ih, hlt] with [flat] using [subst_zeroHeights, subst_fillingHorizon, subst_fillingPolynomial,
      subst_exponentCoefficient, subst_qone]
    exact zero_step _ _ (var 0) (zero_heights_at _ _ (var 0) flat hlt) ih.andE₁ ih.andE₂

/-- A filling whose first `d` columns have height zero has coefficient horizon zero. -/
theorem zero_height_horizon (F b d : PTm n) (flat : Γ ⊢[PRAAx] zeroHeights F d) :
    Γ ⊢[PRAAx] fillingHorizon F b d ≐ zero :=
  (zero_height_law F b d flat).andE₁

/-- A filling whose first `d` columns have height zero has the constant polynomial one: its
coefficient of degree zero is one. -/
theorem zero_height_coefficient (F b d : PTm n) (flat : Γ ⊢[PRAAx] zeroHeights F d) :
    Γ ⊢[PRAAx] exponentCoefficient (fillingPolynomial F b d) (fillingHorizon F b d) zero ≐ qone :=
  (zero_height_law F b d flat).andE₂

/-! ## The seed cell -/

/-- The heights decoded from the height ordinal zero are zero. -/
theorem seed_height_zero (S j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] tableRowHeight S zero j ≐ zero := by
  let B := heightRadix (TerminalSourceFamilyTable.horizon S)
  have read : Γ ⊢[PRAAx] tableRowHeight S zero j ≐ digit B zero j :=
    decoded_height_at (TerminalSourceFamilyTable.horizon S) (columns S) zero j hj
  have quotient : Γ ⊢[PRAAx] digit B zero j ≐ rem zero B := congrAp2 remF (quo_zero _) (.eqRefl _)
  have remainder : Γ ⊢[PRAAx] rem zero B ≐ zero :=
    (Division.div_mod_of_lt (.eqRefl (succ (TerminalSourceFamilyTable.horizon S)))
      (Order.lt_succ_of_le (zero_le _))).andE₂
  exact read.eqTrans (quotient.eqTrans remainder)

/-- A member of a cell at stage zero is the member zero of the cell of the height ordinal zero. -/
theorem seed_member (S c t : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S zero c))) : Γ ⊢[PRAAx] (c ≐ zero) ⋏ (t ≐ zero) := by
  have len := (congrFst (family_at_zero S c hc)).eqTrans (seed_cell_length S c)
  have small : Γ ⊢[PRAAx] lt t (eqb c zero) := lt_congr (.eqRefl _) len ht
  refine .orE (eq_or_ne c zero) ?_ ?_
  · have below : (c ≐ zero) :: Γ ⊢[PRAAx] lt t one := lt_congr (.eqRefl _) (eqb_of_eq Prf.hyp0) small.wk
    exact Prf.hyp0.andI (le_antisymm (Order.le_of_lt_succ below) (zero_le _))
  · exact lt_zero_absurd _ (lt_congr (.eqRefl _) (eqb_of_ne Prf.hyp0) small.wk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotSeed
