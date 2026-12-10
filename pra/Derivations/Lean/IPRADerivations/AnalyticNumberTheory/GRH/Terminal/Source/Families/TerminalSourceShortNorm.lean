import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingGramTransport
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalIntegralCertificateSearch
import IPRADerivations.Analysis.LinearAlgebra.Gram.WeightedGramNamedCovolume
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Core.CommonLemmas

/-!
# The class-summed source norm on filling value rows

The source target metric `New.LevelPlaces.LevelForm.valueMetric` is the identity on
class representatives tensored with the Weyl Gram matrix.
`New.weylGramOver_eq_transpose_mul` factors that Weyl matrix as the transpose
times the original integral filling matrix. Here the rows of `X` in each
class block represent Weyl coordinates, and its columns represent the
chosen short vectors. Their class-summed squared norms agree exactly with
the Gram diagonal of the stacked filling value rows with unit weights.

The norm bounds in `MainInequality.lean` use one common exponential.
The transfer below uses that same upper bound on the finite metric data.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceShortNorm

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianScalarColumnSelection (cell_congr)
open TerminalFillingValueRows (valueRows subst_valueRows)
open TerminalFillingGramTransport (coordinateGram subst_coordinateGram value_gram_at)
open TerminalRowWeightedGram (weightedGram weightedAdjoint subst_weightedAdjoint weighted_adjoint_at)
open TerminalRowGramDiagonal (diagonalValue subst_diagonalValue weighted_gram_diagonal_value)
open TerminalRowGramHadamardSchedule (columnCaps)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalBlockSums (blockBody block_body_at sum_blocks)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (naturalPoint)
open RationalGaussianEmbedding (embed subst_embed)
open RationalGaussianRealPart (embed_congr realBody real_sum)
open RationalSumConstants (constantBody term_constant sum_constant)
open RationalConvexSecants (scale)
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open GaussianGammaCanonicalExponent (constantF)
open GaussianBoundedIntegerExponentialStages (expF)
open GaussianNamedPositiveExponentialOrder (realOrder subst_realOrder)
open TerminalWeightedGramNamedCovolume (namedColumnCaps singleData subst_singleData)
open TerminalIntegralCertificateSearch (boundedCertificate diagramSearch diagram_coordinate_of_exists)
open TerminalIntegralCoefficientCertificate (integerScalar)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingPolynomialRows (commonHorizon coefficientTable)
open TerminalWeylCoefficientSplit (fillingCoordinates)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "gsum" => GaussianRationalFiniteSum.sum
local notation "unitWeight" => (one : PTm 2)

/-- The filling values in one class, with its original Weyl coordinates. -/
def classRows (F X b N k p : PTm n) : PTm n := valueRows F (entry X p) b N k

ipra_subst classRows [subst_valueRows, subst_entry]

private def stackCell (F X b N k r j : PTm n) : PTm n :=
  cell (classRows F X b N k (quo r b)) (rem r b) j

ipra_subst stackCell [subst_cell, subst_classRows, subst_ap2]

private def stackBody : PTm 3 :=
  let data := var 2
  let tail := sndT data
  let dims := sndT tail
  stackCell (fstT data) (fstT tail) (fstT dims) (fstT (sndT dims)) (sndT (sndT dims)) (var 0) (var 1)

/-- Stack every original source class in consecutive filling-row blocks. -/
def stackedRows (F X c b N k : PTm n) : PTm n :=
  table stackBody (b*c) k (pairT F (pairT X (pairT b (pairT N k))))

ipra_subst stackedRows [subst_table, subst_pairT, PTm.subst_mul]

private theorem stack_at (F X c b N k r j : PTm n) (hr : Γ ⊢[PRAAx] lt r (b*c))
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (stackedRows F X c b N k) r j ≐ stackCell F X b N k r j := by
  let D := pairT F (pairT X (pairT b (pairT N k)))
  have tail := snd_pair (Γ := Γ) F (pairT X (pairT b (pairT N k)))
  have dims := tail.sndE
  have widths := dims.sndE
  refine (table_lookup stackBody (b*c) k D r j hr hj).eqTrans ?_
  simp only [stackBody, subst_stackCell, Syn.subst_var, subst_fstT, subst_sndT, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ipra_congr (stackCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [fst_pair _ _, tail.fstE, dims.fstE, widths.fstE, widths.sndE, .eqRefl r, .eqRefl j]
    using [subst_stackCell]

private theorem row_index_lt (b c p r : PTm n) (hp : Γ ⊢[PRAAx] lt p c) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] lt (b*p+r) (b*c) :=
  lt_congr (by ipra_ring) (mul_comm _ _) (Order.mul_add_lt_mul hp hr)

/-- An address in the stacked value table returns the specified class and filling row. -/
theorem stacked_row_at (F X c b N k p r j : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hp : Γ ⊢[PRAAx] lt p c) (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (stackedRows F X c b N k) (b*p+r) j ≐ cell (classRows F X b N k p) r j := by
  refine (stack_at F X c b N k (b*p+r) j (row_index_lt b c p r hp hr) hj).eqTrans ?_
  have h := div_mod_unique_at (Common.pos_of_one_le hb) (.eqRefl (b*p+r)) hr
  have rows : Γ ⊢[PRAAx] classRows F X b N k (quo (b*p+r) b) ≐ classRows F X b N k p := by
    ipra_congr (classRows (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl F, .eqRefl X, .eqRefl b, .eqRefl N, .eqRefl k, h.andE₁] using [subst_classRows]
  exact cell_congr rows h.andE₂ (.eqRefl j)

/-- The source's within-class squared norm, computed using the literal Weyl metric. -/
def classMetric (F X b N k j : PTm n) : PTm n :=
  cell (coordinateGram unitWeight F X b N k zero) j j

ipra_subst classMetric [subst_cell, subst_coordinateGram, PTm.subst_zero]

private def classMetricBody : PTm 2 :=
  let data := var 1
  let tail := sndT data
  let dims := sndT tail
  let widths := sndT dims
  classMetric (fstT data) (entry (fstT tail) (var 0)) (fstT dims) (fstT widths)
    (fstT (sndT widths)) (sndT (sndT widths))

private def classMetricData (F X b N k j : PTm n) : PTm n :=
  pairT F (pairT X (pairT b (pairT N (pairT k j))))

ipra_subst classMetricData [subst_pairT]

private theorem class_metric_body_at (F X b N k j p : PTm n) :
    Γ ⊢[PRAAx] inst2 classMetricBody p (classMetricData F X b N k j) ≐ classMetric F (entry X p) b N k j := by
  simp only [classMetricBody, inst2, subst_classMetric, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) F (pairT X (pairT b (pairT N (pairT k j))))
  have dims := tail.sndE; have widths := dims.sndE; have col := widths.sndE
  ipra_congr (classMetric (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [fst_pair _ _, entry_congr tail.fstE (.eqRefl p), dims.fstE, widths.fstE, col.fstE, col.sndE]
    using [classMetricData, subst_classMetric]

/-- Sum the original coordinate-metric squared norms over all target classes. -/
def sourceShortNorm (F X c b N k j : PTm n) : PTm n :=
  fstT (gsum classMetricBody c (classMetricData F X b N k j))

ipra_subst sourceShortNorm [subst_fstT, GaussianRationalFiniteSum.subst_sum, subst_classMetricData]

set_option maxHeartbeats 1000000 in
private theorem stack_dot_block (F X c b N k p j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hp : Γ ⊢[PRAAx] lt p c) (hj : Γ ⊢[PRAAx] lt j k) :
    let Y := stackedRows F X c b N k
    let D := scalarData (weightedAdjoint unitWeight Y (b*c) k zero) Y j j
    let Z := classRows F X b N k p
    Γ ⊢[PRAAx] gsum (offB scalarBody) b (pairT (b*p) D) ≐
      scalarDot (weightedAdjoint unitWeight Z b k zero) Z b j j := by
  intro Y D Z
  refine GaussianRationalFiniteSum.sum_congr_bounded (offB scalarBody) scalarBody b (pairT (b*p) D)
    (scalarData (weightedAdjoint unitWeight Z b k zero) Z j j) (.allI (.impI ?_))
  let s (t : PTm n) := Syn.shift t
  let r : PTm (n+1) := var 0
  let Δ := lt r (s b) :: Γ.map Fm.shift
  let Y' := stackedRows (s F) (s X) (s c) (s b) (s N) (s k)
  let Z' := classRows (s F) (s X) (s b) (s N) (s k) (s p)
  let DY := weightedAdjoint unitWeight Y' (s b*s c) (s k) zero
  let DZ := weightedAdjoint unitWeight Z' (s b) (s k) zero
  have hr : Δ ⊢[PRAAx] lt r (s b) := Prf.hyp0
  have hp' : Δ ⊢[PRAAx] lt (s p) (s c) := (Order.shift_lt hp).wk
  have hj' : Δ ⊢[PRAAx] lt (s j) (s k) := (Order.shift_lt hj).wk
  have e := stacked_row_at (s F) (s X) (s c) (s b) (s N) (s k) (s p) r (s j)
    (Order.shift_one_le hb).wk hp' hr hj'
  have adY : Δ ⊢[PRAAx] cell DY (s j) (s b*s p+r) ≐ qmul (naturalPoint one) (point (cell Y' (s b*s p+r) (s j))) := by
    simpa only [DY, inst2, PTm.subst_succ, PTm.subst_zero] using
      weighted_adjoint_at unitWeight Y' (s b*s c) (s k) zero hj' (row_index_lt (s b) (s c) (s p) r hp' hr)
  have adZ : Δ ⊢[PRAAx] cell DZ (s j) r ≐ qmul (naturalPoint one) (point (cell Z' r (s j))) := by
    simpa only [DZ, inst2, PTm.subst_succ, PTm.subst_zero] using weighted_adjoint_at unitWeight Z' (s b) (s k) zero hj' hr
  have ad := adY.eqTrans ((qmul_congr (.eqRefl _) (point_congr e)).eqTrans adZ.eqSymm)
  simpa only [Y, D, Z, s, r, Δ, Y', Z', DY, DZ, Syn.shift, subst_pairT, PTm.subst_mul, PTm.subst_zero,
    subst_scalarData, subst_weightedAdjoint, subst_stackedRows, subst_classRows] using
    (GaussianRationalFiniteProduct.offset_at (Γ := Δ) scalarBody (s b*s p) r (scalarData DY Y' (s j) (s j))).eqTrans
      ((scalar_body_at (Γ := Δ) DY Y' (s j) (s j) (s b*s p+r)).eqTrans
        ((qmul_congr ad e).eqTrans (scalar_body_at (Γ := Δ) DZ Z' (s j) (s j) r).eqSymm))

private theorem stacked_gram_at (F X c b N k j : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (weightedGram unitWeight (stackedRows F X c b N k) (b*c) k zero) j j ≐
      gsum classMetricBody c (classMetricData F X b N k j) := by
  let Y := stackedRows F X c b N k
  let D := scalarData (weightedAdjoint unitWeight Y (b*c) k zero) Y j j
  refine (right_map_cell (weightedAdjoint unitWeight Y (b*c) k zero) Y k (b*c) k j j hj hj).eqTrans ?_
  refine (sum_blocks scalarBody b c D).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded (blockBody scalarBody) classMetricBody c (pairT b D)
    (classMetricData F X b N k j) (.allI (.impI ?_))
  let s (t : PTm n) := Syn.shift t
  let p : PTm (n+1) := var 0
  let Δ := lt p (s c) :: Γ.map Fm.shift
  let Y' := stackedRows (s F) (s X) (s c) (s b) (s N) (s k)
  let D' := scalarData (weightedAdjoint unitWeight Y' (s b*s c) (s k) zero) Y' (s j) (s j)
  let Z' := classRows (s F) (s X) (s b) (s N) (s k) p
  have hj' : Δ ⊢[PRAAx] lt (s j) (s k) := (Order.shift_lt hj).wk
  simpa only [Y, D, s, p, Δ, Y', D', Syn.shift, subst_pairT, PTm.subst_mul, PTm.subst_zero,
    subst_scalarData, subst_weightedAdjoint, subst_stackedRows, subst_classMetricData] using
    (block_body_at scalarBody (s b) p D').eqTrans
      ((stack_dot_block (s F) (s X) (s c) (s b) (s N) (s k) p (s j) (Order.shift_one_le hb).wk Prf.hyp0 hj').eqTrans
        ((right_map_cell (weightedAdjoint unitWeight Z' (s b) (s k) zero) Z' (s k) (s b) (s k) (s j) (s j) hj' hj').eqSymm.eqTrans
          ((value_gram_at unitWeight (s F) (entry (s X) p) (s b) (s N) (s k) zero (s j) (s j) hj' hj').eqTrans
            (class_metric_body_at (Γ := Δ) (s F) (s X) (s b) (s N) (s k) (s j) p).eqSymm)))

private theorem canonical_embed_real (d : PTm n) (h : Γ ⊢[PRAAx] RationalNormalForm.wellFormed d) :
    Γ ⊢[PRAAx] fstT (embed d) ≐ d :=
  (fst_pair _ _).eqTrans (RationalNormalForm.well_formed_unique _ _ (RationalArithmetic.recode_guard d) h
    (RationalGaussianEmbedding.rational_cross _ _ (RationalArithmetic.recode_equal d)))

/-- The unscaled source norm is exactly the computed weighted Gram column norm. -/
theorem source_short_norm_at (F X c b N k j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] sourceShortNorm F X c b N k j ≐ diagonalValue unitWeight (stackedRows F X c b N k) (b*c) zero j :=
  let d := diagonalValue unitWeight (stackedRows F X c b N k) (b*c) zero j
  (congrFst ((stacked_gram_at F X c b N k j hb hj).eqSymm.eqTrans
    (weighted_gram_diagonal_value unitWeight _ (b*c) k zero j hj))).eqTrans
    (canonical_embed_real d (RationalFiniteSum.sum_well_formed _ _ _))

/-- A common squared-norm bound for one column on every original class. -/
def sourceClassNormCaps (F X c b N k j L : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift c) ⟶ rationalLE
    (diagonalValue unitWeight (classRows (Syn.shift F) (Syn.shift X) (Syn.shift b) (Syn.shift N)
      (Syn.shift k) (var 0)) (Syn.shift b) zero (Syn.shift j)) (Syn.shift L))

ipra_subst sourceClassNormCaps [subst_lt, subst_rationalLE, subst_classRows, subst_diagonalValue,
  PTm.subst_zero, Syn.subst_shift, Syn.shift_subst]

private theorem class_real_norm_at (F X b N k j p : PTm n) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] fstT (inst2 classMetricBody p (classMetricData F X b N k j)) ≐
      diagonalValue unitWeight (classRows F X b N k p) b zero j :=
  let d := diagonalValue unitWeight (classRows F X b N k p) b zero j
  (congrFst ((class_metric_body_at F X b N k j p).eqTrans
    ((value_gram_at unitWeight F (entry X p) b N k zero j j hj hj).eqSymm.eqTrans
      (weighted_gram_diagonal_value unitWeight (classRows F X b N k p) b k zero j hj)))).eqTrans
    (canonical_embed_real d (RationalFiniteSum.sum_well_formed _ _ _))

/-- The literal class sum increases the common per-class bound by exactly
the original class count. -/
theorem source_short_norm_le_class_count (F X c b N k j L : PTm n)
    (hj : Γ ⊢[PRAAx] lt j k) (hL : Γ ⊢[PRAAx] RationalNormalForm.wellFormed L)
    (cap : Γ ⊢[PRAAx] sourceClassNormCaps F X c b N k j L) :
    Γ ⊢[PRAAx] rationalLE (sourceShortNorm F X c b N k j) (scale c L) := by
  let z := classMetricData F X b N k j; let t := realBody classMetricBody
  refine rationalLE_congr (real_sum (Γ := Γ) classMetricBody c z).eqSymm
    ((sum_constant (Γ := Γ) c L hL).eqTrans (multiply_commutative L (natCode c)))
    (RationalFiniteSum.sum_monotone t constantBody c z L (.allI (.impI ?_)))
  let s (u : PTm n) := Syn.shift u; let p : PTm (n+1) := var 0
  let Δ := lt p (s c) :: Γ.map Fm.shift
  have h : Δ ⊢[PRAAx] rationalLE (diagonalValue unitWeight (classRows (s F) (s X) (s b) (s N) (s k) p) (s b) zero (s j)) (s L) :=
    .impE cap.allOpen.wk Prf.hyp0
  rw [← term_constant p (s L)] at h
  simpa only [Δ, p, t, z, s, Syn.shift, subst_classMetricData, realBody,
    RationalFiniteSum.term, inst2, subst_fstT] using
    rationalLE_congr (class_real_norm_at (Γ := Δ) (s F) (s X) (s b) (s N) (s k) (s j) p (Order.shift_lt hj).wk).eqSymm
      (.eqRefl _) h

/-- Combine the class-count factor with the chain norm factor exactly. -/
theorem class_count_scale (c m L : PTm n) : Γ ⊢[PRAAx] scale c (scale m L) ≐ scale (c*m) L :=
  (multiply_associative (natCode c) (natCode m) L).eqSymm.eqTrans
    (multiply_congr (natCode_multiply c m) (.eqRefl _))

/-- A cap on each computed original source norm, with the common original upper bound. -/
def sourceNormCaps (F X c b N k L : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift k) ⟶
    rationalLE (sourceShortNorm (Syn.shift F) (Syn.shift X) (Syn.shift c)
      (Syn.shift b) (Syn.shift N) (Syn.shift k) (var 0)) (Syn.shift L))

ipra_subst sourceNormCaps [subst_lt, subst_rationalLE, subst_sourceShortNorm, Syn.subst_shift, Syn.shift_subst]

/-- Transfer the same common upper bound to the column cap used by Gram Hadamard. -/
theorem column_caps_of_source_short_norm (F X c b N k L : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (cap : Γ ⊢[PRAAx] sourceNormCaps F X c b N k L) :
    Γ ⊢[PRAAx] columnCaps unitWeight (stackedRows F X c b N k) (b*c) k zero L := by
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let Δ := lt (var 0) (s k) :: Γ.map Fm.shift
  simpa only [Δ, s, Syn.shift, subst_stackedRows, PTm.subst_mul, PTm.subst_zero] using
    rationalLE_congr (source_short_norm_at (s F) (s X) (s c) (s b) (s N) (s k) (var 0)
      (Order.shift_one_le hb).wk (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (s k))) (.eqRefl (s L))
      (.impE cap.allOpen.wk Prf.hyp0)

/-- The integral filling matrix from the diagram's increasing fillings and selected basis. -/
def diagramFillingMatrix (D P radix degree N : PTm n) : PTm n :=
  let b := retainedFillingCount D degree
  let rows := increasingPolynomials D degree
  let basis := diagramPolynomials D P degree N
  let H := commonHorizon rows basis radix degree b N
  fillingCoordinates (coefficientTable rows radix degree b H) (coefficientTable basis radix degree N H)
    b N (succ H)

/-- The matrix used in the norm is the original coefficient readout, whose cells
are the integers in the accepted expansion witness. -/
theorem diagram_filling_matrix_at (D P radix degree N a B i j : PTm n)
    (cert : Γ ⊢[PRAAx] boundedCertificate D P radix degree N a B)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D degree)) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (diagramFillingMatrix D P radix degree N) i j ≐
      integerScalar (cell (sndT (diagramSearch D P radix degree N a B)) i j) :=
  diagram_coordinate_of_exists D P radix degree N a B i j cert hi hj

/-- Present the literal diagram's class-summed source norm with the same rational code
as the Gram diagonal of its original stacked filling value rows. -/
theorem diagram_short_norm_at (D P radix degree X c N k j : PTm n)
    (hb : Γ ⊢[PRAAx] le one (retainedFillingCount D degree)) (hj : Γ ⊢[PRAAx] lt j k) :
    let F := diagramFillingMatrix D P radix degree N
    let b := retainedFillingCount D degree
    Γ ⊢[PRAAx] sourceShortNorm F X c b N k j ≐ diagonalValue unitWeight (stackedRows F X c b N k) (b*c) zero j :=
  source_short_norm_at _ _ _ _ _ _ _ hb hj

/-- A bound on every source metric norm by the same named exponential used for covolume. -/
def sourceNamedNormCaps (f : PR 2) (F X c b N k R y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift k) ⟶ realOrder constantF (expF f)
    (embed (sourceShortNorm (Syn.shift F) (Syn.shift X) (Syn.shift c) (Syn.shift b)
      (Syn.shift N) (Syn.shift k) (var 0))) (singleData (Syn.shift k) (Syn.shift R) (Syn.shift y)))

ipra_subst sourceNamedNormCaps [subst_lt, subst_realOrder, subst_embed, subst_sourceShortNorm,
  subst_singleData, Syn.subst_shift, Syn.shift_subst, Syn.subst_var]

private theorem named_cap_congr (f : PR 2) {u v t : PTm n}
    (e : Γ ⊢[PRAAx] u ≐ v) (h : Γ ⊢[PRAAx] realOrder constantF (expF f) u t) :
    Γ ⊢[PRAAx] realOrder constantF (expF f) v t := by
  simpa only [subst_realOrder, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
    Prf.eqSubst (realOrder constantF (expF f) (var 0) (var 1) : Fm PTm 2) ![u,t] ![v,t]
      (fun i => by fin_cases i; exact e; exact .eqRefl t)
      (by simpa only [subst_realOrder, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using h)

/-- The covolume argument receives the same named bound with its original exponent. -/
theorem named_column_caps_of_source_short_norm (f : PR 2) (F X c b N k R y : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (cap : Γ ⊢[PRAAx] sourceNamedNormCaps f F X c b N k R y) :
    Γ ⊢[PRAAx] namedColumnCaps f unitWeight (stackedRows F X c b N k) (b*c) k zero R y := by
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let Δ := lt (var 0) (s k) :: Γ.map Fm.shift
  simpa only [Δ, s, Syn.shift, subst_stackedRows, PTm.subst_mul, PTm.subst_zero] using
    named_cap_congr f (embed_congr (source_short_norm_at (s F) (s X) (s c) (s b) (s N) (s k) (var 0)
      (Order.shift_one_le hb).wk (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (s k))))
      (.impE cap.allOpen.wk Prf.hyp0)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceShortNorm
