import IPRADerivations.Core.EvalTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramPermutation

/-! Exact versions of the window bounds when translating the pair
of columns preserves the scalar product. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramPermutation

open_ipra
open HeckeColengthFiniteInvolution
  (boundedLeftInverse sum_reindex_left_inverse involution_mapped_at)
open LeanProofs.IPRA.BlockSum (blkB blk_at block_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def first (f : PTm 2) : PTm 2 := inst2 f (var 0) (fstT (var 1))
private def second (f : PTm 2) : PTm 2 := inst2 f (var 0) (sndT (var 1))

private theorem first_at (f : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (first f) i (pairT x y) ≐ inst2 f i x := by
  ipra_eval [first]
  exact congrInst2 f (.eqRefl _) (fst_pair _ _)

private theorem second_at (f : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (second f) i (pairT x y) ≐ inst2 f i y := by
  ipra_eval [second]
  exact congrInst2 f (.eqRefl _) (snd_pair _ _)

theorem reindex_eq (f g p inv : PTm 2) (G x y z : PTm n)
    (perm : Γ ⊢[PRAAx] boundedLeftInverse p inv G z)
    (cells : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift G) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (inst2 p (var 0) (Syn.shift z)) (Syn.shift y))) :
    Γ ⊢[PRAAx] ap2 (sumF f) G x ≐ ap2 (sumF g) G y := by
  have lifted : Γ ⊢[PRAAx] boundedLeftInverse (first p) (first inv) G (pairT z y) := by
    unfold boundedLeftInverse
    ipra_enter [hi]
    ipra_rw [first_at p,first_at inv]
    exact perm.allOpen.wk.impE hi
  have e := sum_reindex_left_inverse (second g) _ _ _ _ lifted
  refine Prf.eqTrans ?_ (e.eqTrans ?_)
  · apply sum_congr_bounded
    ipra_enter [hi]
    rw [involution_mapped_at]
    ipra_rw [second_at g,first_at p]
    exact cells.allOpen.wk.impE hi
  · apply sum_congr_bounded
    ipra_enter [_hi]
    exact second_at _ _ _ _

theorem window_eq (f g : PTm 2) (m a b x y : PTm n)
    (cells : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (Syn.shift a+var 0) (Syn.shift x) ≐ inst2 g (Syn.shift b+var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] window f m a x ≐ window g m b y := by
  unfold window
  apply sum_congr_bounded
  ipra_enter [hi]
  exact (inst2_offB_pair _ _ _ _).eqTrans
    ((cells.allOpen.wk.impE hi).eqTrans (inst2_offB_pair _ _ _ _).eqSymm)

theorem permuted_eq (f g p inv : PTm 2) (G d a b x y z : PTm n)
    (perm : Γ ⊢[PRAAx] boundedLeftInverse p inv G z)
    (cells : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift G) ⟶
      window f (Syn.shift d) (Syn.shift a+var 0*Syn.shift d) (Syn.shift x) ≐
        window g (Syn.shift d) (Syn.shift b+inst2 p (var 0) (Syn.shift z)*Syn.shift d)
          (Syn.shift y))) :
    Γ ⊢[PRAAx] window f (G*d) a x ≐ window g (G*d) b y := by
  unfold window
  refine (block_sum _ _ _ _).eqTrans (Prf.eqTrans
    (reindex_eq _ _ p inv _ _ _ _ perm ?_) (block_sum _ _ _ _).eqSymm)
  ipra_enter [hi]
  exact (window_at _ _ _ _ _).eqTrans ((cells.allOpen.wk.impE hi).eqTrans (window_at _ _ _ _ _).eqSymm)

theorem windows_eq (f g : PTm 2) (G d a x y : PTm n)
    (cells : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift G) ⟶
      window f (Syn.shift d) (Syn.shift a+var 0*Syn.shift d) (Syn.shift x) ≐
        window g (Syn.shift d) (var 0*Syn.shift d) (Syn.shift y))) :
    Γ ⊢[PRAAx] window f (G*d) a x ≐ ap2 (sumF g) (G*d) y := by
  unfold window
  refine (block_sum _ _ _ _).eqTrans (Prf.eqTrans ?_ (block_sum _ _ _ _).eqSymm)
  apply sum_congr_bounded
  ipra_enter [hi]
  exact (window_at _ _ _ _ _).eqTrans ((cells.allOpen.wk.impE hi).eqTrans (blk_at _ _ _ _).eqSymm)

#print axioms permuted_eq
#print axioms windows_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramPermutation
