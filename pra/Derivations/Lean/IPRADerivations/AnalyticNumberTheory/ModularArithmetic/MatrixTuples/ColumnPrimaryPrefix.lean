import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryRestriction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryFamily

/-! # Factoring a family of primary weights along a companion prefix

On any matrix whose first diagonal block consists of one or more
copies of one companion, the transform is the primary weight for that
companion multiplied by the sum of all coefficients with this label.
The coefficients need not be constant on fibers. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid size subst_size)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H r b z T X g i : PTm n} {D W : PTm 2}

def fiberTerm (D W : PTm 2) (c : ZB) (i L x j : PTm n) :=
  c.val i L * ZT.ofNat (eqb (inst2 (tag D W) i x) j)

def fiberBody (D W : PTm 2) (c : ZB) : ZB :=
  let v := fiberTerm D W c (var 0) (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))
  ⟨v.pos,v.neg⟩

def fiberSum (D W : PTm 2) (c : ZB) (p N z d H : PTm n) :=
  (fiberBody D W c).sum (size p N) (pairT (size p N) (pairT (data p N z) (pairT d H)))

ipra_subst fiberTerm [ZB.subst_val,ZT.subst_mul,ZT.subst_ofNat,subst_eqb,subst_inst2]
ipra_subst fiberSum [ZB.subst_sum,subst_size,subst_data]

theorem fiberBody_at (D W : PTm 2) (c : ZB) (i L x j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((fiberBody D W c).val i (pairT L (pairT x j))) (fiberTerm D W c i L x j) := by
  change Γ ⊢[PRAAx] ZT.eq ((fiberTerm D W c (var 0) (fstT (var 1)) (fstT (sndT (var 1)))
    (sndT (sndT (var 1)))).subst ![i,pairT L (pairT x j)]) _
  simp only [subst_fiberTerm,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair] using [subst_fiberTerm,ZT.subst_eq]
  exact ZT.derive rfl

theorem prefix_term (c : ZB) (h : Γ ⊢[PRAAx] valid p d H)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] le b r)
    (a : Γ ⊢[PRAAx] packedWord p (d*r) g ≐ blockCode p (d*r) (d*b) (standard p d H r) T X)
    (v : Γ ⊢[PRAAx] components D W p (d*r) z) (hi : Γ ⊢[PRAAx] lt i (size p (d*r))) :
    let x := data p (d*r) z
    let L := size p (d*r)
    Γ ⊢[PRAAx] ZT.eq ((table D W c).val i g x)
      (primary.val g (primaryData p (d*r) d H) * (fiberBody D W c).val i (pairT L (pairT x (pairT d H)))) := by
  have u := primary_prefix_value h (components_at v hi).andE₁ hl hb a
  apply ZT.derive
  rw [ZT.toZ_eq (table_at _ _ _ _ _ _ _ _),ZT.toZ_mul,ZT.toZ_eq (fiberBody_at _ _ _ _ _ _ _)]
  unfold term fiberTerm
  rw [tag_at,ZT.toZ_mul,ZT.toZ_eq u,ZT.toZ_mul,ZT.toZ_mul]
  ring

theorem transform_prefix (c : ZB) (h : Γ ⊢[PRAAx] valid p d H)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] le b r)
    (a : Γ ⊢[PRAAx] packedWord p (d*r) g ≐ blockCode p (d*r) (d*b) (standard p d H r) T X)
    (v : Γ ⊢[PRAAx] components D W p (d*r) z) :
    Γ ⊢[PRAAx] ZT.eq ((table D W c).cols.val g (arguments p (d*r) z))
      (fiberSum D W c p (d*r) z d H * primary.val g (primaryData p (d*r) d H)) := by
  apply ZT.derive
  unfold arguments fiberSum
  rw [ZT.toZ_eq (ZB3.cols_val _ _ _ _),ZT.toZ_mul,_root_.mul_comm]
  apply ZB.toZ_sum_scale
  ipra_enter [hi] with [h,hl,hb,a,v] using [subst_valid,subst_components,subst_packedWord,subst_blockCode,
    subst_standard,subst_primaryData,subst_size,subst_data,ZT.subst_eq,ZT.subst_mul,ZB.subst_val]
  apply ZT.derive
  rw [ZT.toZ_eq (ZB3.colBody_val _ _ _ _)]
  exact ZT.toZ_eq (prefix_term c h hl hb a v hi)

#print axioms fiberBody_at
#print axioms prefix_term
#print axioms transform_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
