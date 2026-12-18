import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrefixPacket
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrefixPermutation

/-! # Direct cancellation on a parabolic coset of the radical

For g with a leading block made of copies of one invertible companion,
the packet sums to zero on gU. The affine change of variable in the
upper-right block accounts for both the companion and the offset.
No normalization, rank or positivity condition on the packet is used. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum)
open RationalSignedPairing (moved)
open RationalGaussianEmbedding (scalarZero)
open PackedRectangle (size subst_size)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H r b T Z g z : PTm n} {D W : PTm 2}

theorem prefix_coset_zero (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero))
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b r)
    (ht : Γ ⊢[PRAAx] lt T (size p (monus (d*r) (d*b)) (monus (d*r) (d*b))))
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p (d*r) one))
    (a : Γ ⊢[PRAAx] tupleWord p (d*r) g ≐ blockCode p (d*r) (d*b) (standard p d H r) T Z)
    (v : Γ ⊢[PRAAx] components D W p (d*r) z) :
    Γ ⊢[PRAAx] sum (moved leftRadical (tuplePacket D W)) (size p (d*b) (monus (d*r) (d*b)))
      (pairT (leftData p (d*r) (d*b) g) (tupleData p (d*r) z)) ≐ scalarZero := by
  refine (tuple_sample_sum _ _ _ _ _ _ _ (prefix_permutation r b Z h hn)).eqTrans ?_
  refine prefix_packet_zero h hn hl hb ht v ?_
  ipra_enter [hx] with [h,hn,hl,hb,ht,hg,a] using [subst_valid,subst_size,subst_prefixShift,
    subst_tupleWord,subst_blockCode,subst_standard,subst_sampleData,subst_leftData,Tuple.subst_total,
    subst_inst2,subst_packedWord]
  exact prefix_read h hn hl (le_of_lt hb) ht hg a hx

#print axioms prefix_coset_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
