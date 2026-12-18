import IPRADerivations.Algebra.FiniteFields.Words.PrimaryTranspose
import IPRADerivations.Algebra.FiniteFields.Words.PrimaryConjugation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleFrame
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockDualProduct

/-! # The marked packet is invariant under block duality -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_size)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Algebra.FiniteFields (primary_transpose primary_conjugation subst_primaryValue)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding subst_size
open PackedRectangle (blockDual subst_blockDual blockSwap_basis blockDual_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m t d H i j z : PTm n} {D W : PTm 2}

theorem primary_dual_at (hf : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] valid p d H) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (e : Γ ⊢[PRAAx] packedWord p N j ≐ blockDual p N m t (packedWord p N i)) :
    Γ ⊢[PRAAx] ZT.eq (primary.val j (inputs p N d zero H)) (primary.val i (inputs p N d zero H)) := by
  have a : Γ ⊢[PRAAx] lt (packedWord p N i) (PackedRectangle.size p N N) :=
    code_lt _ hf.andE₁ hf.andE₂.andE₁
  apply ZT.derive
  rw [ZT.toZ_eq (primary_at _ _ _ _ _ _),ZT.toZ_eq (primary_at _ _ _ _ _ _)]
  apply ZT.toZ_eq
  ipra_rw [e] using [ZT.subst_eq,subst_primaryValue]
  apply ZT.derive
  unfold blockDual
  rw [ZT.toZ_eq (primary_conjugation _ h (blockSwap_basis hf.andE₁ hn)),ZT.toZ_eq (primary_transpose h a)]

theorem transform_dual (c : ZB) (hf : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] components D W p N z) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (e : Γ ⊢[PRAAx] packedWord p N j ≐ blockDual p N m t (packedWord p N i)) :
    let f := (table D W c).cols
    let y := arguments p N z
    Γ ⊢[PRAAx] ZT.eq (f.val j y) (f.val i y) := by
  apply ZT.derive
  unfold arguments
  rw [ZT.toZ_eq (ZB3.cols_val _ _ _ _),ZT.toZ_eq (ZB3.cols_val _ _ _ _)]
  apply ZB.toZ_sum_congr
  ipra_enter [hi] with [hf,h,hn,e] using [subst_field,subst_components,subst_packedWord,
    subst_blockDual,subst_data,subst_size,ZB.subst_val]
  have r := primary_dual_at hf (components_at h hi).andE₁ hn e
  apply ZT.derive
  rw [ZT.toZ_eq (ZB3.colBody_val _ _ _ _),ZT.toZ_eq (ZB3.colBody_val _ _ _ _),
    ZT.toZ_eq (table_at _ _ _ _ _ _ _ _),ZT.toZ_eq (table_at _ _ _ _ _ _ _ _)]
  simp only [term,primaryData,ZT.toZ_mul,ZT.toZ_eq r]

theorem tuple_packet_dual (hf : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] components D W p N z) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one))
    (e : Γ ⊢[PRAAx] tupleWord p N j ≐ blockDual p N m t (tupleWord p N i)) :
    let f := tuplePacket D W
    let y := tupleData p N z
    Γ ⊢[PRAAx] inst2 f j y ≐ inst2 f i y := by
  have r := (tupleWord_read hf hj).eqTrans (e.eqTrans (blockDual_eq _ _ _ _ (tupleWord_read hf hi).eqSymm))
  exact (tuplePacket_at _ _ _ _ _ _).eqTrans
    ((Analysis.RationalSignedScale.at_equal _ hf.andE₂.andE₁ (transform_dual _ hf h hn r)).eqTrans
      (tuplePacket_at _ _ _ _ _ _).eqSymm)

#print axioms primary_dual_at
#print axioms transform_dual
#print axioms tuple_packet_dual

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
