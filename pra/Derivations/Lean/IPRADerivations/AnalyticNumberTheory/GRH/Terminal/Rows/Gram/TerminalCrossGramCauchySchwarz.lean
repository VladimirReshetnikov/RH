import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowMinorGram
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramSchwarz
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramHadamardReal
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalWeightedGramNamedCovolume

/-! # Cauchy–Schwarz for the original cross Gram determinant

Use the two-column Gram matrix of exterior minors. Its off-diagonal
cell is the cross determinant, and the diagonal cells are the two
self Gram determinants of the same original row families.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossGramCauchySchwarz

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGammaCanonicalExponent (constant_at)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (qnormSq subst_qnormSq)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianScalarRectangularDeterminant (determinant_ordered_sum subst_rectangularProduct)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply select_zero select_one)
open RationalGaussianEmbedding (embed)
open TerminalRowGramDiagonal (diagonalValue weighted_gram_diagonal_value)
open TerminalRowGramPivotOrder (determinantValue)
open TerminalRowGramSchwarz (gram_cell_schwarz)
open TerminalRowMinorGram (crossGram minorPairTable exteriorWeight exteriorData exterior_gram_at)
open TerminalRowWeightedGram (weightedGram weighted_gram_ordered_sum subst_weightedAdjoint)
open TerminalWeightedGramNamedCovolume (diagonal_constant_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cross_det_self (w : PTm 2) (A b N x : PTm n) :
    Γ ⊢[PRAAx] scalarDet (crossGram w A A b N x) N ≐ scalarDet (weightedGram w A b N x) N :=
  (determinant_ordered_sum _ _ _ _).eqTrans (weighted_gram_ordered_sum w A b N x).eqSymm

private theorem cross_values_congr (w : PTm 2) (b N x : PTm n) {A A' B B' : PTm n}
    (a : Γ ⊢[PRAAx] A ≐ A') (b' : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] scalarDet (crossGram w A B b N x) N ≐ scalarDet (crossGram w A' B' b N x) N := by
  ipra_congr (scalarDet (crossGram w (var 0) (var 1) (var 2) (var 3) (var 4)) (var 3) : PTm 5)
    with [a, b', .eqRefl b, .eqRefl N, .eqRefl x]
    using [crossGram, subst_scalarDet, subst_rectangularProduct, subst_weightedAdjoint]

/-- The cross determinant has squared modulus at most the product of
the actual self determinants, with the original row weights. -/
theorem cross_gram_determinant_schwarz (w : PTm 2) (A B b N x : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (scalarDet (crossGram w A B b N x) N))
      (multiply (determinantValue w A b N x) (determinantValue w B b N x)) := by
  let E := minorPairTable A B b N
  let d := exteriorData b N x
  let M := pw b N
  let u := exteriorWeight w
  let G := weightedGram u E M two d
  have h0 : Γ ⊢[PRAAx] lt zero two := Order.lt_succ_of_le (zero_le one)
  have h1 : Γ ⊢[PRAAx] lt one two := Order.lt_succ_of_le (le_refl one)
  have sel0 := select_zero (Γ := Γ) _ A B (.eqRefl zero)
  have sel1 := select_one (Γ := Γ) _ A B (.eqRefl one)
  have left := (exterior_gram_at w A B b N x zero zero hb h0 h0).eqTrans
    ((cross_values_congr w b N x sel0 sel0).eqTrans (cross_det_self w A b N x))
  have right := (exterior_gram_at w A B b N x one one hb h1 h1).eqTrans
    ((cross_values_congr w b N x sel1 sel1).eqTrans (cross_det_self w B b N x))
  have cross := (exterior_gram_at w A B b N x zero one hb h0 h1).eqTrans
    (cross_values_congr w b N x sel0 sel1)
  have diag (j : PTm n) (h : Γ ⊢[PRAAx] lt j two) :
      Γ ⊢[PRAAx] fstT (cell G j j) ≐ diagonalValue u E M d j :=
    (congrFst (weighted_gram_diagonal_value u E M two d j h)).eqTrans
      ((congrFst (constant_at zero (embed (diagonalValue u E M d j)))).eqSymm.eqTrans
        (diagonal_constant_at u zero E M d j))
  have leftRead := (diag zero h0).eqSymm.eqTrans (congrFst left)
  have rightRead := (diag one h1).eqSymm.eqTrans (congrFst right)
  have crossRead : Γ ⊢[PRAAx] qnormSq (cell G zero one) ≐ qnormSq (scalarDet (crossGram w A B b N x) N) := by
    ipra_congr (qnormSq (var 0) : PTm 1) with [cross] using [subst_qnormSq]
  exact rationalLE_congr crossRead (multiply_congr leftRead rightRead)
    (gram_cell_schwarz u E M one d zero (Order.lt_succ_of_le (zero_le zero)))

/-- A common positive-denominator bound on both actual self determinants
bounds the absolute value of the original cross determinant. -/
theorem cross_gram_bound_of_self_caps (w : PTm 2) (A B b N x U V : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hV : Γ ⊢[PRAAx] le one V)
    (ha : Γ ⊢[PRAAx] rationalLE (determinantValue w A b N x) (RationalIntegerNormalization.normalize (ZT.ofNat U) V))
    (hc : Γ ⊢[PRAAx] rationalLE (determinantValue w B b N x) (RationalIntegerNormalization.normalize (ZT.ofNat U) V)) :
    Γ ⊢[PRAAx] GaussianRationalMetric.bounded (scalarDet (crossGram w A B b N x) N) U V := by
  let q := RationalIntegerNormalization.normalize (ZT.ofNat U) V
  have val : Γ ⊢[PRAAx] RationalArithmetic.represents q (ZT.ofNat U) V :=
    RationalIntegerNormalization.normalize_preserves_value _ _ hV
  have hq := GaussianRationalL1.nonnegative_of_representation q U V hV val
  have hB := (TerminalRowGramHadamardReal.weighted_gram_real_nonnegative w B b N x hb).andE₂
  have signB := GaussianRationalL1.nonnegative_of_lower _ _ (GaussianRationalSyntheticBounds.natCode_nonnegative zero) hB
  have up := RationalAlgebra.multiply_monotone₂ _ _ q q signB hq ha hc
  let square := GaussianRationalMetric.squaredTolerance U V
  have power : Γ ⊢[PRAAx] multiply q q ≐ square := by
    apply RationalFiniteSum.canonical_equal _ _ _ _ (V*V) (V*V) (RationalArithmetic.multiply_guard _ _)
      (RationalNormalForm.normalize_well_formed _ _ (Common.one_le_mul V V hV hV))
      (RationalRepresentations.represents_multiply _ _ _ _ _ _ val val)
      (GaussianRationalMetric.squared_tolerance_represents _ _ hV)
      (Common.one_le_mul V V hV hV) (Common.one_le_mul V V hV hV)
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat]
    ipra_simps
  exact rationalLE_congr (.eqRefl _) power
    (RationalArgmin.transitive (cross_gram_determinant_schwarz w A B b N x hb) up)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossGramCauchySchwarz
