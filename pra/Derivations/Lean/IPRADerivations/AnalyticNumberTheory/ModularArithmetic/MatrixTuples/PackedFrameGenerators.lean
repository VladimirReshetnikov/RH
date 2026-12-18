import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockInclusion
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomGenerators
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameRetraction

/-! # Generators and splitting maps from a rectangular frame

The column blocks of the frame intertwine the source and target.
The matching row blocks of a single left inverse split the generators
and annihilate all the other generators. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d t k T B M L i j : PTm n}

def frameColumn : PTm 2 :=
  let a := fstT (var 1)
  let p := fstT (fstT a)
  let t := sndT (fstT a)
  let d := fstT (sndT a)
  let k := sndT (sndT a)
  mul p t (d*k) d (sndT (var 1)) (inclusion p d k (var 0))

def inverseRow : PTm 2 :=
  let a := fstT (var 1)
  rowBlock (fstT (fstT a)) (fstT (sndT a)) (sndT (sndT a)) (sndT (fstT a)) (sndT (var 1)) (var 0)

theorem frameColumn_at (p t d k M j : PTm n) :
    Γ ⊢[PRAAx] inst2 frameColumn j (dims p t d k M) ≐ mul p t (d*k) d M (inclusion p d k j) := by
  unfold dims
  ipra_eval [frameColumn,subst_mul,subst_inclusion]

theorem inverseRow_at (p t d k L j : PTm n) :
    Γ ⊢[PRAAx] inst2 inverseRow j (dims p t d k L) ≐ rowBlock p d k t L j := by
  unfold dims
  ipra_eval [inverseRow,subst_rowBlock]

theorem frame_generators (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] lt B (size p d d))
    (e : Γ ⊢[PRAAx] mul p t t (d*k) T M ≐ mul p t (d*k) (d*k) M (copies p d k B)) :
    Γ ⊢[PRAAx] homGenerators frameColumn p d t k T B (dims p t d k M) := by
  have h := le_trans Common.one_le_two hp
  unfold homGenerators
  ipra_enter [_hj] with [hp,hd,h,hb,e] using [subst_mul,subst_dims,subst_size,subst_copies]
  ipra_rw [frameColumn_at] using [subst_mul]
  refine (mul_assoc _ _ _ _ _ _ _ h).eqSymm.eqTrans ((mul_eq _ _ _ _ e (.eqRefl _)).eqTrans ?_)
  exact (mul_assoc _ _ _ _ _ _ _ h).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) (copies_inclusion _ _ hp hd hb)).eqTrans (mul_assoc _ _ _ _ _ _ _ h).eqSymm)

theorem frame_pair (j : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i k)
    (e : Γ ⊢[PRAAx] mul p (d*k) t (d*k) L M ≐ unit p (d*k)) :
    Γ ⊢[PRAAx] mul p d t d (inst2 inverseRow i (dims p t d k L)) (inst2 frameColumn j (dims p t d k M)) ≐
      rowBlock p d k d (inclusion p d k j) i := by
  have h := le_trans Common.one_le_two hp
  exact (mul_eq _ _ _ _ (inverseRow_at _ _ _ _ _ _) (frameColumn_at _ _ _ _ _ _)).eqTrans
    ((rowBlock_mul_right _ _ _ _ _ h hi).eqSymm.eqTrans
      (rowBlock_eq _ _ _ _ _ (frame_recovers hp e (inclusion_lt _ _ _ h))))

theorem frame_split (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (e : Γ ⊢[PRAAx] mul p (d*k) t (d*k) L M ≐ unit p (d*k)) :
    Γ ⊢[PRAAx] splitMaps frameColumn inverseRow p d t k (dims p t d k M) (dims p t d k L) := by
  have h := le_trans Common.one_le_two hp
  unfold splitMaps
  ipra_enter [hi] with [hp,h,hd,e] using [subst_splitsNext,subst_dims,subst_unit,subst_mul]
  refine .andI ?_ ((frame_pair _ hp hi e).eqTrans (inclusion_same h hd hi))
  unfold killsEarlier
  ipra_enter [hj] with [hp,h,hd,e,hi] using [subst_mul,subst_unit,subst_dims]
  exact (frame_pair _ hp hi e).eqTrans (inclusion_other h hd hi (Order.ne_symm (Common.ne_of_lt hj)))

#print axioms frame_generators
#print axioms frame_split

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
