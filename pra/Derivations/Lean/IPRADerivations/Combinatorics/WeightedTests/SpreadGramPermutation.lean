import IPRADerivations.Foundations.RuntimePermutationInvolution
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.BlockSum
import IPRADerivations.Core.RewriteTactics

/-! Comparing two rectangular sums when the rows are related by a
permutation. The row labels, their inverse, and both matrices can
use different parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramPermutation

open_ipra
open HeckeColengthFiniteInvolution
  (boundedLeftInverse sum_reindex_left_inverse involutionMappedBody involution_mapped_at)
open LeanProofs.IPRA.BlockSum (blkB blk_at block_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def read (f : PTm 2) (first : Bool) : PTm 2 :=
  inst2 f (var 0) (if first then fstT (var 1) else sndT (var 1))

private theorem read_at (f : PTm 2) (first : Bool) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (read f first) i (pairT x y) ≐ inst2 f i (if first then x else y) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x y] (read f first) ≐ _
  cases first <;>
    simp only [read,Bool.false_eq_true,if_false,if_true,subst_inst2,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one,subst_fstT,subst_sndT]
  · exact congrInst2 f (.eqRefl _) (snd_pair _ _)
  · exact congrInst2 f (.eqRefl _) (fst_pair _ _)

theorem reindex (f g p inv : PTm 2) (G x y z : PTm n)
    (perm : Γ ⊢[PRAAx] boundedLeftInverse p inv G z)
    (cells : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift G) ⟶
      le (inst2 f (var 0) (Syn.shift x))
        (inst2 g (inst2 p (var 0) (Syn.shift z)) (Syn.shift y)))) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) G x) (ap2 (sumF g) G y) := by
  have lifted : Γ ⊢[PRAAx] boundedLeftInverse (read p true) (read inv true) G (pairT z y) := by
    unfold boundedLeftInverse
    ipra_enter [hi]
    have h := perm.allOpen.wk.impE hi
    ipra_rw [read_at p true,read_at inv true]
    exact h
  have reorder := sum_reindex_left_inverse (read g false) _ _ _ _ lifted
  have drop : Γ ⊢[PRAAx] ap2 (sumF (read g false)) G (pairT z y) ≐ ap2 (sumF g) G y := by
    apply sum_congr_bounded
    ipra_enter [_hi]
    exact read_at _ false _ _ _
  refine le_congr (.eqRefl _) (reorder.eqTrans drop) (sum_le_params _ _ _ _ _ ?_)
  ipra_enter [hi]
  rw [involution_mapped_at]
  ipra_rw [read_at g false,read_at p true]
  exact cells.allOpen.wk.impE hi

def window (f : PTm 2) (m a x : PTm n) := ap2 (sumF (offB f)) m (pairT a x)

ipra_subst window

theorem window_at (f : PTm 2) (i d a x : PTm n) :
    Γ ⊢[PRAAx] inst2 (blkB (offB f)) i (pairT d (pairT a x)) ≐
      window f d (a+i*d) x := by
  refine (blk_at _ _ _ _).eqTrans ?_
  unfold window
  apply sum_congr_bounded
  ipra_enter [_hj]
  refine (inst2_offB_pair _ _ _ _).eqTrans ((inst2_offB_pair _ _ _ _).eqTrans ?_)
  exact (congrInst2 _ (by ipra_ring) (.eqRefl _)).eqTrans (inst2_offB_pair _ _ _ _).eqSymm

theorem window_bound (f g : PTm 2) (m a b x y : PTm n)
    (cells : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      le (inst2 f (Syn.shift a+var 0) (Syn.shift x))
        (inst2 g (Syn.shift b+var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] le (window f m a x) (window g m b y) := by
  unfold window
  apply sum_le_params
  ipra_enter [hi]
  ipra_rw [inst2_offB_pair f,inst2_offB_pair g]
  exact cells.allOpen.wk.impE hi

theorem permuted_windows (f g p inv : PTm 2) (G d a b x y z : PTm n)
    (perm : Γ ⊢[PRAAx] boundedLeftInverse p inv G z)
    (cells : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift G) ⟶
      le (window f (Syn.shift d) (Syn.shift a+var 0*Syn.shift d) (Syn.shift x))
        (window g (Syn.shift d) (Syn.shift b+inst2 p (var 0) (Syn.shift z)*Syn.shift d)
          (Syn.shift y)))) :
    Γ ⊢[PRAAx] le (window f (G*d) a x) (window g (G*d) b y) := by
  unfold window
  refine le_congr (block_sum _ _ _ _).eqSymm (block_sum _ _ _ _).eqSymm
    (reindex _ _ p inv _ _ _ _ perm ?_)
  ipra_enter [hi]
  exact le_congr (window_at _ _ _ _ _).eqSymm (window_at _ _ _ _ _).eqSymm
    (cells.allOpen.wk.impE hi)

theorem windows (f g : PTm 2) (G d a x y : PTm n)
    (cells : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift G) ⟶
      le (window f (Syn.shift d) (Syn.shift a+var 0*Syn.shift d) (Syn.shift x))
        (window g (Syn.shift d) (var 0*Syn.shift d) (Syn.shift y)))) :
    Γ ⊢[PRAAx] le (window f (G*d) a x) (ap2 (sumF g) (G*d) y) := by
  unfold window
  refine le_congr (block_sum _ _ _ _).eqSymm (block_sum _ _ _ _).eqSymm
    (sum_le_params _ _ _ _ _ ?_)
  ipra_enter [hi]
  exact le_congr (window_at _ _ _ _ _).eqSymm (blk_at _ _ _ _).eqSymm (cells.allOpen.wk.impE hi)

#print axioms permuted_windows
#print axioms windows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramPermutation
