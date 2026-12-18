import IPRADerivations.Algebra.FiniteFields.Words.PrimaryTriangular
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPacketCancellation

/-! # Cancellation of the full packet for arbitrary diagonal blocks

Read the matrices of the sample on the survivor list, cancel each
label separately in the signed table, then apply the common scale.
Neither diagonal block needs to be semisimple. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid)
open LeanProofs.IPRA.Algebra.FiniteFields
  (primary_triangular_sum triangularValues subst_primaryValue)
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedPairing (moved)
open LeanProofs.IPRA.Foundations.SignedSampledColumns
open PackedRectangle (size subst_size triangular subst_triangular)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m t A T d H y z i X : PTm n} {D W s : PTm 2}

def readsBlock (s : PTm 2) (p N m t A T y : PTm n) :=
  let sh := fun v : PTm n => Syn.shift v
  Fm.all (lt (var 0) (size (sh p) (sh m) (sh t)) ⟶
    packedWord (sh p) (sh N) (inst2 s (var 0) (sh y)) ≐
      triangular (sh p) (sh N) (sh m) (sh t) (sh A) (var 0) (sh T))

ipra_subst readsBlock [Syn.shift_subst,Syn.subst_shift,subst_size,subst_packedWord,subst_inst2,
  subst_triangular]

theorem block_read (h : Γ ⊢[PRAAx] readsBlock s p N m t A T y)
    (hx : Γ ⊢[PRAAx] lt X (size p m t)) :
    Γ ⊢[PRAAx] packedWord p N (inst2 s X y) ≐ triangular p N m t A X T := by
  ipra_elim h at X with [hx] using [readsBlock,subst_size,subst_packedWord,subst_inst2,subst_triangular]

theorem sample_primary_zero (h : Γ ⊢[PRAAx] valid p d H) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (hm : Γ ⊢[PRAAx] le one m) (ht : Γ ⊢[PRAAx] le one t)
    (a : Γ ⊢[PRAAx] lt A (size p m m)) (b : Γ ⊢[PRAAx] lt T (size p t t))
    (e : Γ ⊢[PRAAx] readsBlock s p N m t A T y) :
    Γ ⊢[PRAAx] ZT.eq ((sample s primary).sum (size p m t) (pairT y (primaryData p N d H)))
      (ZT.ofNat zero) := by
  refine primary_triangular_sum h hn hm ht a b ?_
  unfold triangularValues
  ipra_enter [hx] with [e] using [subst_readsBlock,subst_size,subst_primaryData,subst_triangular,
    ZT.subst_eq,ZB.subst_val,subst_primaryValue]
  ipra_rw [(block_read e hx).eqSymm] using [ZT.subst_eq,subst_primaryValue]
  apply ZT.derive
  rw [ZT.toZ_eq (Foundations.SignedSampledColumns.sample_at _ _ _ _ _)]
  exact ZT.toZ_eq (primary_at _ _ _ zero _ _)

theorem sample_row_zero (c : ZB) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (hm : Γ ⊢[PRAAx] le one m) (ht : Γ ⊢[PRAAx] le one t)
    (a : Γ ⊢[PRAAx] lt A (size p m m)) (b : Γ ⊢[PRAAx] lt T (size p t t))
    (e : Γ ⊢[PRAAx] readsBlock s p N m t A T y)
    (v : Γ ⊢[PRAAx] components D W p N z) (hi : Γ ⊢[PRAAx] lt i (GRH.WordField.size p N)) :
    Γ ⊢[PRAAx] ZT.eq ((sampled s (table D W c)).rowBody.sum (size p m t)
      (pairT i (pairT y (data p N z)))) (ZT.ofNat zero) := by
  exact sampled_row_of_primary_zero c (sample_primary_zero (components_at v hi).andE₁ hn hm ht a b e)

theorem parabolic_packet_zero (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (hm : Γ ⊢[PRAAx] le one m) (ht : Γ ⊢[PRAAx] le one t)
    (a : Γ ⊢[PRAAx] lt A (size p m m)) (b : Γ ⊢[PRAAx] lt T (size p t t))
    (e : Γ ⊢[PRAAx] readsBlock s p N m t A T y)
    (v : Γ ⊢[PRAAx] components D W p N z) :
    Γ ⊢[PRAAx] sum (moved s (packet D W)) (size p m t) (pairT y (packetData p N z)) ≐ scalarZero := by
  refine sampled_packet_zero (le_trans hm (le_of_eq_add hn)) ?_
  ipra_enter [hi] with [hn,hm,ht,a,b,e,v] using [subst_size,subst_data,subst_primaryData,subst_inst2,
    subst_readsBlock,subst_components,ZT.subst_eq,ZB.subst_sum,ZT.subst_ofNat]
  exact sample_primary_zero (components_at v hi).andE₁ hn hm ht a b e

#print axioms sample_primary_zero
#print axioms sample_row_zero
#print axioms parabolic_packet_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
