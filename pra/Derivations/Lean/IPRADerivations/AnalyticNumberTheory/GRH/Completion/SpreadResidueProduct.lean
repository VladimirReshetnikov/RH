import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueKernel
import IPRADerivations.Foundations.SignedSumScale
import IPRADerivations.Core.BlockSum

/-! Sum one complete block of a scalar multiple of the integer
residue kernel. The scalar and the two residue labels are free
object terms, independent of the block coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueKernel

open_ipra
open LeanProofs.IPRA.Foundations.SignedSumScale (sum_scale)
open LeanProofs.IPRA.BlockSum (blkB blk_at block_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem subst_test {m : ℕ} (σ : Fin n → PTm m) (q a b : PTm n) :
    (test q a b).subst σ = test (Syn.subst σ q) (Syn.subst σ a) (Syn.subst σ b) := by
  simp [test,ZT.subst]

private def product : ZT 2 :=
  let u := var 1
  let q := fstT u
  test q (fstT (sndT u)) (var 0) * test q (sndT (sndT u)) (var 0)

def productBody : ZB := ⟨product.pos,product.neg⟩

theorem product_at (q a b i : PTm n) :
    ZT.toZ Γ (productBody.val i (pairT q (pairT a b))) =
      ZT.toZ Γ (test q a i * test q b i) := by
  change ZT.toZ Γ (product.subst ![i,pairT q (pairT a b)]) = _
  simp only [product,ZT.subst_mul,subst_test,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  apply ZT.toZ_eq
  ipra_rw [fst_pair q _,snd_pair q _,fst_pair a b,snd_pair a b] using [ZT.subst_eq,subst_test]
  exact ZT.derive rfl

theorem scaled (f : ZB) (x q a b : PTm n) (K : ZT n)
    (ha : Γ ⊢[PRAAx] lt a q) (hb : Γ ⊢[PRAAx] lt b q)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift q) ⟶ ZT.eq (f.val (var 0) (Syn.shift x))
      ((K.subst fun i => var i.succ) * (test (Syn.shift q) (Syn.shift a) (var 0) *
        test (Syn.shift q) (Syn.shift b) (var 0))))) :
    ZT.toZ Γ (f.sum q x) = ZT.toZ Γ K * (Groth.ι (Q.mk Γ q)*ZT.toZ Γ (test q a b)) := by
  have p : Γ ⊢[PRAAx] products productBody q (pairT q (pairT a b)) q a b := by
    unfold products
    ipra_enter [_hi]
    exact ZT.derive (product_at _ _ _ _)
  refine (sum_scale f productBody q (pairT q (pairT a b)) x K ?_).trans ?_
  · ipra_enter [hi]
    apply ZT.derive
    rw [ZT.toZ_mul,product_at]
    have t := ZT.toZ_eq (h.allOpen.wk.impE hi)
    rw [ZT.toZ_mul] at t
    exact t
  · rw [dot _ _ _ _ _ ha hb p]

def block (f : ZB) : ZB := ⟨blkB f.pos,blkB f.neg⟩

def offset (f : ZB) : ZB := ⟨offB f.pos,offB f.neg⟩

theorem blocks (f : ZB) (N q x : PTm n) :
    ZT.toZ Γ (f.sum (N*q) x) = ZT.toZ Γ ((block f).sum N (pairT q x)) := by
  simp only [ZB.toZ_sum,block,natEq (block_sum _ _ _ _)]

theorem block_at (f : ZB) (i q x : PTm n) :
    ZT.toZ Γ ((block f).val i (pairT q x)) =
      ZT.toZ Γ ((offset f).sum q (pairT (i*q) x)) := by
  simp only [ZB.toZ_val,ZB.toZ_sum,block,offset,natEq (blk_at _ _ _ _)]

theorem offset_at (f : ZB) (i j x : PTm n) :
    ZT.toZ Γ ((offset f).val j (pairT i x)) = ZT.toZ Γ (f.val (i+j) x) := by
  simp only [ZB.toZ_val,offset,natEq (inst2_offB_pair _ _ _ _)]

#print axioms scaled
#print axioms blocks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueKernel
