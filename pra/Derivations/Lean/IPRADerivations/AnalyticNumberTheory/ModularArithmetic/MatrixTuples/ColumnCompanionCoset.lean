import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalCartesianPermutation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearSlice
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCompanionPacket
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnParabolicReindex
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalRotate

/-! # Cancellation for line translates admitting a companion basis -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_mul
open LeanProofs.IPRA.Analysis
open GaussianRationalPermutationSum (range_at)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalProjectedEnergy (cosetIndex cosetData)
open RationalSignedPairing (moved)
open RationalPermutationSum (permutes_identity)
open PackedRectangle (size subst_size shear shear_count shear_slice shearFamily shearFamily_at shearData
  subst_shearData subst_conjugate cyclicLineBasis subst_cyclicLineBasis)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N K J g X i j : PTm n}

theorem shear_read (X : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) :
    Γ ⊢[PRAAx] packedWord p N (inst2 (samplesAt leftRadical (var 0)) X
      (sampleData p N (leftData p N one g) zero)) ≐
      PackedRectangle.mul p N N N (tupleWord p N g) (shear p N (monus N one) X) := by
  have hn := hf.andE₂.andE₁
  have l := radical_tuple_lt X hf hn
  have e := leftRadical_at (Γ := Γ) p N one g X
  have h := lt_congr e.eqSymm (.eqRefl _) (range_at _ _ _ _ (Tuple.permutes_ranks hf.andE₁ hg).andE₁ l)
  refine (sample_word (s := var 0) (i := X) (w := zero) hf h).eqTrans ?_
  ipra_rw [e] using [subst_tupleWord]
  exact (tupleWord_product hf hg l).eqTrans
    (PackedRectangle.mul_eq _ _ _ _ (.eqRefl _) (radical_tuple_code X hf hn))

theorem companion_coset_zero (hf : Γ ⊢[PRAAx] field p N) (hn : Γ ⊢[PRAAx] le two N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one))
    (a : Γ ⊢[PRAAx] cyclicLineBasis p N (tupleWord p N g) K J) :
    Γ ⊢[PRAAx] sum (moved leftRadical (tuplePacket degreeCode lowerCode)) (size p one (monus N one))
      (pairT (leftData p N one g) (tupleData p N (canonicalData p N))) ≐ scalarZero := by
  have h := eq_add_of_le hf.andE₂.andE₁
  have v := shear_slice hf.andE₁ h (tupleWord_frame hf hg) a
  refine (tuple_sample_sum _ _ _ _ _ _ _ (permutes_identity _ zero)).eqTrans ?_
  refine companion_packet_zero hf.andE₂.andE₂ hn (shear_count _ h) v (.andI a.andE₁ ?_)
  ipra_enter [_hx] with [hf,hg] using [subst_field,Tuple.subst_total,subst_size,subst_tupleWord,
    subst_packedWord,subst_inst2,subst_sampleData,subst_leftData,subst_shearData,subst_conjugate]
  refine (shearFamily_at _ _ _ _ _ _ _).eqTrans ?_
  exact PackedRectangle.mul_eq _ _ _ _ (PackedRectangle.mul_eq _ _ _ _
    (.eqRefl _) (shear_read _ hf hg).eqSymm) (.eqRefl _)

theorem canonical_companion_radical (hf : Γ ⊢[PRAAx] field p N) (hn : Γ ⊢[PRAAx] le two N)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one))
    (a : Γ ⊢[PRAAx] cyclicLineBasis p N (tupleWord p N
      (inst2 (Tuple.permutation false) i (pairT j (Tuple.args p N one)))) K J) :
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    let x := cosetData i j (radicalData p N one) (Tuple.args p N one)
    Γ ⊢[PRAAx] sum (moved idx (tuplePacket degreeCode lowerCode)) (pw (pw p one) (monus N one))
      (pairT x (tupleData p N (canonicalData p N))) ≐ scalarZero := by
  have hg := range_at _ _ _ _ (Tuple.permutes_ranks hf.andE₁ hj).andE₁ hi
  have v := (canonical_labels hf.andE₂.andE₂ hf.andE₂.andE₁).andE₁
  exact (radical_rotate hf hf.andE₂.andE₁ hi hj v).eqTrans (companion_coset_zero hf hn hg a)

#print axioms canonical_companion_radical

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
