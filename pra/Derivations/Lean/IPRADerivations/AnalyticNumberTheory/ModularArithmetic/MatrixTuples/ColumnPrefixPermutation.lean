import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrefixProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedAffinePermutation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleReindex
import IPRADerivations.Algebra.FiniteFields.Words.CompanionInverse

/-! # Reindexing a parabolic translate by its actual upper rectangle -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base back subst_back)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator (point subst_point)
open LeanProofs.IPRA.Algebra.FiniteFields (companionMatrix subst_companionMatrix multiplicationMatrix
  subst_multiplicationMatrix matrix_right_inverse companion_inverse nonzero_point)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size
open LeanProofs.IPRA.Analysis
open GaussianRationalPermutationSum (range_at)
open RationalPermutationSum (permutes)
open RationalSignedPairing (moved moved_at)
open PackedRectangle (size copies subst_copies copies_inverse affineLeft affineLeft_at affineLeftData
  subst_affineLeftData affineLeft_permutation affineLeft_after_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H r b X T Z g : PTm n}

def prefixShift (p d H r b Z : PTm n) :=
  let D := copies p d b (companionMatrix p d H)
  let E := copies p d b (multiplicationMatrix p d H (back p d H (point p d H)))
  affineLeftData p (d*b) (monus (d*r) (d*b)) D E Z

def leftRadical := moved radicalTupleAt (Tuple.permutation false)

def leftData (p N i g : PTm n) :=
  pairT (radicalData p N i) (pairT g (Tuple.args p N one))

ipra_subst prefixShift [subst_affineLeftData,subst_copies,subst_companionMatrix,
  subst_multiplicationMatrix,subst_back,subst_point]
ipra_subst leftData [subst_radicalData,Tuple.subst_args]

theorem leftRadical_at (p N i g X : PTm n) :
    Γ ⊢[PRAAx] inst2 leftRadical X (leftData p N i g) ≐
      inst2 (Tuple.permutation false) (radicalTuple p N i X) (pairT g (Tuple.args p N one)) :=
  (moved_at _ _ _ _ _).eqTrans (congrInst2 _ (radicalTuple_at _ _ _ _) (.eqRefl _))

theorem prefix_permutation (r b Z : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero)) :
    Γ ⊢[PRAAx] permutes (affineLeft true) (affineLeft false) (size p (d*b) (monus (d*r) (d*b)))
      (prefixShift p d H r b Z) := by
  have l := copies_inverse b (base h) h.andE₂.andE₁ (companion_inverse h hn)
  have r' := copies_inverse b (base h) h.andE₂.andE₁ (matrix_right_inverse h (nonzero_point h hn))
  have a := affineLeft_permutation (monus (d*r) (d*b)) Z (base h) l r'
  exact .andI a.andE₂.andE₁ (.andI a.andE₁ (.andI a.andE₂.andE₂.andE₂ a.andE₂.andE₂.andE₁))

theorem prefix_read (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero))
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] le b r)
    (ht : Γ ⊢[PRAAx] lt T (size p (monus (d*r) (d*b)) (monus (d*r) (d*b))))
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p (d*r) one))
    (a : Γ ⊢[PRAAx] tupleWord p (d*r) g ≐ blockCode p (d*r) (d*b) (standard p d H r) T Z)
    (hx : Γ ⊢[PRAAx] lt X (size p (d*b) (monus (d*r) (d*b)))) :
    let N := d*r
    let i := d*b
    let f := PrimaryFamily.samplesAt leftRadical (affineLeft true)
    let u := PrimaryFamily.sampleData p N (leftData p N i g) (prefixShift p d H r b Z)
    Γ ⊢[PRAAx] packedWord p N (inst2 f X u) ≐ blockCode p N i (standard p d H r) T X := by
  have hf := companion_field h (le_trans hl hb)
  let Y := inst2 (affineLeft true) X (prefixShift p d H r b Z)
  have l := radical_tuple_lt Y hf (mul_le_mul_left d hb)
  have e := leftRadical_at (Γ := Γ) p (d*r) (d*b) g Y
  have lt := lt_congr e.eqSymm (.eqRefl _) (range_at _ _ _ _ (Tuple.permutes_ranks (base h) hg).andE₁ l)
  refine (PrimaryFamily.sample_word hf lt).eqTrans ?_
  ipra_rw [e] using [subst_tupleWord]
  refine (prefix_product Y h hl hb ht hg a).eqTrans ?_
  have r' := copies_inverse b (base h) h.andE₂.andE₁ (matrix_right_inverse h (nonzero_point h hn))
  have eq := (affineLeft_at (Γ := Γ) p (d*b) (monus (d*r) (d*b)) _ _ Z Y).eqSymm.eqTrans
    (affineLeft_after_inverse Z (base h) r' hx)
  ipra_rw [eq] using [subst_blockCode]

#print axioms leftRadical_at
#print axioms prefix_permutation
#print axioms prefix_read

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
