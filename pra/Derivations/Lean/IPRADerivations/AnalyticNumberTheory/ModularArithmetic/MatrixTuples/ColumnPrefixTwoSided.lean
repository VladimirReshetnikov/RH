import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrefixCoset
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalRotate

/-! # Vanishing of two-sided radical translates with a companion prefix

The product ji, in this order, determines whether the companion
criterion applies to the sum over iUj. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size
open LeanProofs.IPRA.Analysis
open GaussianRationalPermutationSum (range_at)
open RationalFiniteSum (sum subst_sum)
open RationalProjectedEnergy (cosetIndex cosetData subst_cosetData)
open RationalSignedPairing (moved)
open RationalGaussianEmbedding (scalarZero)
open PackedRectangle (size subst_size)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N L d H r b T Z i j z : PTm n} {D W : PTm 2}

theorem prefix_two_sided (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero))
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b r)
    (ht : Γ ⊢[PRAAx] lt T (size p (monus (d*r) (d*b)) (monus (d*r) (d*b))))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p (d*r) one))
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total p (d*r) one))
    (a : Γ ⊢[PRAAx] tupleWord p (d*r)
      (inst2 (Tuple.permutation false) i (pairT j (Tuple.args p (d*r) one))) ≐
        blockCode p (d*r) (d*b) (standard p d H r) T Z)
    (v : Γ ⊢[PRAAx] components D W p (d*r) z) :
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    let x := cosetData i j (radicalData p (d*r) (d*b)) (Tuple.args p (d*r) one)
    Γ ⊢[PRAAx] sum (moved idx (tuplePacket D W)) (size p (d*b) (monus (d*r) (d*b)))
      (pairT x (tupleData p (d*r) z)) ≐ scalarZero := by
  have hf := companion_field h (le_trans hl (le_of_lt hb))
  have hg := range_at _ _ _ _ (Tuple.permutes_ranks hf.andE₁ hj).andE₁ hi
  exact (radical_rotate hf (mul_le_mul_left d (le_of_lt hb)) hi hj v).eqTrans
    (prefix_coset_zero h hn hl hb ht hg a v)

theorem prefix_two_sided_at (en : Γ ⊢[PRAAx] N ≐ d*r) (el : Γ ⊢[PRAAx] L ≐ d*b)
    (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero))
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b r)
    (ht : Γ ⊢[PRAAx] lt T (size p (monus N L) (monus N L)))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one))
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one))
    (a : Γ ⊢[PRAAx] tupleWord p N
      (inst2 (Tuple.permutation false) i (pairT j (Tuple.args p N one))) ≐
        blockCode p N L (standard p d H r) T Z)
    (v : Γ ⊢[PRAAx] components D W p N z) :
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    let x := cosetData i j (radicalData p N L) (Tuple.args p N one)
    Γ ⊢[PRAAx] sum (moved idx (tuplePacket D W)) (size p L (monus N L))
      (pairT x (tupleData p N z)) ≐ scalarZero := by
  ipra_rw [en,el] at ht using [subst_size]
  ipra_rw [en] at hi using [Tuple.subst_total]
  ipra_rw [en] at hj using [Tuple.subst_total]
  ipra_rw [en] at v using [subst_components]
  ipra_rw [en,el] at a using [subst_tupleWord,subst_inst2,Tuple.subst_args,subst_blockCode]
  dsimp only
  ipra_rw [en,el] using [subst_sum,subst_size,subst_pairT,subst_cosetData,subst_radicalData,
    Tuple.subst_args,subst_tupleData]
  exact prefix_two_sided h hn hl hb ht hi hj a v

#print axioms prefix_two_sided_at
#print axioms prefix_two_sided

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
