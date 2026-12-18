import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnBlockSum
import IPRADerivations.Combinatorics.FrameMoments.LiftAveraging

/-! # Applying the lift count to an upper-right matrix block

The perturbations are indexed by i × d matrices and the upper-right
blocks by i × (N−i) matrices. At fixed T it suffices either to rule
out every matrix or to give the lift counts and identify the final
height. No rank or invertibility test is imposed on T here. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FrameMoments
  (height liftStages cancel_lifts alternatingProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d N i S T K x y u z : PTm n} {t L a b : PTm 2} {f : ZB}

def blockVoid (f : ZB) (p N i S T z : PTm n) :=
  Fm.all (lt (var 0) (pw (pw (Syn.shift p) (Syn.shift i)) (monus (Syn.shift N) (Syn.shift i))) ⟶
    ZT.eq ((raw f).val (blockCode (Syn.shift p) (Syn.shift N) (Syn.shift i)
      (Syn.shift S) (Syn.shift T) (var 0)) (rawData (Syn.shift p) (Syn.shift N) (Syn.shift z)))
      (ZT.ofNat zero))

def blockHeights (f : ZB) (t : PTm 2) (p N i S T d K z x : PTm n) :=
  Fm.all (lt (var 0) (pw (pw (Syn.shift p) (Syn.shift i)) (monus (Syn.shift N) (Syn.shift i))) ⟶
    ZT.eq ((raw f).val (blockCode (Syn.shift p) (Syn.shift N) (Syn.shift i)
      (Syn.shift S) (Syn.shift T) (var 0)) (rawData (Syn.shift p) (Syn.shift N) (Syn.shift z)))
      (alternatingProduct (pw (Syn.shift p) (Syn.shift d))
        (pred (height t (Syn.shift K) (Syn.shift x) (var 0)))))

ipra_subst blockVoid [Syn.shift_subst,Syn.subst_shift,ZT.subst_eq,ZB.subst_val,
  ZT.subst_ofNat,subst_blockCode,subst_rawData]
ipra_subst blockHeights [Syn.shift_subst,Syn.subst_shift,ZT.subst_eq,ZB.subst_val,
  Combinatorics.FrameMoments.subst_alternatingProduct,Combinatorics.FrameMoments.subst_height,
  subst_blockCode,subst_rawData]

theorem block_zero_of_void (h : Γ ⊢[PRAAx] blockVoid f p N i S T z) :
    Γ ⊢[PRAAx] ZT.eq (blockSum f p N i S T z) (ZT.ofNat zero) := by
  apply ZT.derive
  unfold blockSum
  refine (Foundations.SignedIncidence.constant_sum (K := ZT.ofNat zero) ?_).trans (by simp)
  unfold blockVoid at h
  ipra_enter [hx] using [subst_blockData]
  apply ZT.derive
  rw [blockWeight_at _ _ _ _ hx]
  exact ZT.toZ_eq (h.allOpen.wk.impE hx)

theorem block_zero_of_lifts (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] liftStages t L a b (pw (pw p i) (monus N i))
      (pw (pw p i) d) (pw p d) K x y u)
    (e : Γ ⊢[PRAAx] blockHeights f t p N i S T d K z x) :
    Γ ⊢[PRAAx] ZT.eq (blockSum f p N i S T z) (ZT.ofNat zero) := by
  have hq := le_trans hp (le_base_pw hd)
  have hb := pw_one_le (pw_one_le (le_trans Common.one_le_two hp) i) d
  unfold blockSum
  refine cancel_lifts hq hb hk h ?_
  unfold blockHeights at e
  unfold Combinatorics.FrameMoments.finalWeights
  ipra_enter [hx] using [subst_blockData]
  apply ZT.derive
  rw [blockWeight_at _ _ _ _ hx]
  exact ZT.toZ_eq (e.allOpen.wk.impE hx)

#print axioms block_zero_of_void
#print axioms block_zero_of_lifts

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
