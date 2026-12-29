import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDecoratedCounts
import IPRADerivations.Combinatorics.DecoratedBijection

/-! # One reversal rule for all ordered pairs of vertices

The readers for a move and its decoration receive the endpoints in
order. Applying the same rule with the endpoints exchanged gives the
inverse. This supplies both directions of a bijection of the flat
indices from a single local test at each ordered pair. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg)
open LeanProofs.IPRA.Combinatorics.DecoratedBijection
open LeanProofs.IPRA.Combinatorics.FiniteBijection (inst2_sgB)

variable {n : ℕ} {Γ : List (Fm PTm n)} {s : Side} {f d h y b P : PTm 2}
  {E Z W r K i j H B J D a k x z : PTm n}

def swapEnds (w : PTm n) :=
  pairT (fstT (sndT w)) (pairT (fstT w) (sndT (sndT w)))

def swapEnds₂ (p : PTm 2) : PTm 2 := inst2 p (var 0) (swapEnds (var 1))

def swapEnds₃ (m : PTm 3) : PTm 3 := inst3 m (var 0) (var 1) (swapEnds (var 2))

def opposite (s : Side) : Side where
  keep := swapEnds₂ s.keep
  width := swapEnds₂ s.width
  move := swapEnds₃ s.move
  decoration := swapEnds₃ s.decoration

theorem swapEnds₂_at (p : PTm 2) (a i j z : PTm n) :
    Γ ⊢[PRAAx] inst2 (swapEnds₂ p) a (pairT i (pairT j z)) ≐ inst2 p a (pairT j (pairT i z)) := by
  ipra_eval! [swapEnds₂,swapEnds,subst_inst2]

theorem swapEnds₃_at (m : PTm 3) (a k i j z : PTm n) :
    Γ ⊢[PRAAx] inst3 (swapEnds₃ m) a k (pairT i (pairT j z)) ≐ inst3 m a k (pairT j (pairT i z)) := by
  ipra_eval! [swapEnds₃,swapEnds,subst_inst3]

private theorem block_of_column
    (c : Γ ⊢[PRAAx] decoratedColumn f d P H B i x z) (ha : Γ ⊢[PRAAx] lt a H) :
    Γ ⊢[PRAAx] inst2 f i (inst2 d a x) ≐ ap2 (sumF (offB (sg P))) B (pairT (a*B) z) := by
  ipra_elim c at a with [ha] using [decoratedColumn,subst_inst2,subst_ap2,subst_pairT]

theorem decoratedColumn.swap
    (c : Γ ⊢[PRAAx] decoratedColumn f d P H B i x (pairT j (pairT i z))) :
    Γ ⊢[PRAAx] decoratedColumn f d (swapEnds₂ P) H B i x (pairT i (pairT j z)) := by
  unfold decoratedColumn
  ipra_enter [ha] with [c] using [subst_decoratedColumn,subst_pairT,subst_ap2,subst_inst2]
  refine (block_of_column c ha).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [_hk] using [subst_pairT]
  refine (inst2_offB_pair _ _ _ _).eqTrans (Prf.eqTrans ?_ (inst2_offB_pair _ _ _ _).eqSymm)
  rw [inst2_sgB,inst2_sgB]
  exact Common.congrSg (swapEnds₂_at _ _ _ _ _).eqSymm

theorem opposite_image
    (p : Γ ⊢[PRAAx] image s (opposite s) B J D a k (pairT j (pairT i z))) :
    Γ ⊢[PRAAx] image (opposite s) s B J D a k (pairT i (pairT j z)) := by
  dsimp only [image,encode,opposite] at p ⊢
  ipra_rw* [swapEnds₂_at,swapEnds₃_at] at p using [subst_inst2,subst_inst3,sg,Signum.sg]
  ipra_rw* [swapEnds₃_at] using [subst_inst2,subst_inst3,sg,Signum.sg]
  exact p

theorem opposite_reversal
    (p : Γ ⊢[PRAAx] reversal s (opposite s) H B J D (pairT j (pairT i z))) :
    Γ ⊢[PRAAx] reversal (opposite s) s H B J D (pairT i (pairT j z)) := by
  unfold reversal reverseMove
  ipra_enter [ha,hk,on] with [p] using [subst_reversal,subst_image,subst_pairT,subst_inst2,sg,Signum.sg]
  dsimp only [opposite] at on
  ipra_rw [swapEnds₂_at] at on using [sg,Signum.sg]
  exact opposite_image (reversal.pair p ha hk on)

/-- Only the column out of i and the reversal of moves out of i are tested. -/
def reversalAt (f d h y b : PTm 2) (s : Side) (i j x z : PTm n) :=
  let w := pairT i (pairT j z)
  let H := inst2 h i x
  let B := inst2 b i (pairT j z)
  (inst2 s.width zero w ≐ B) ⋏ decoratedColumn f d s.keep H B j (inst2 y i x) w ⋏
    reversal s (opposite s) H B (inst2 h j x) (inst2 b j (pairT i z)) w

def reversalRow (f d h y b : PTm 2) (s : Side) (r i x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    reversalAt f d h y b s (Syn.shift i) (var 0) (Syn.shift x) (Syn.shift z))

def decoratedReversal (f d h y b : PTm 2) (s : Side) (r x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    reversalRow f d h y b s (Syn.shift r) (var 0) (Syn.shift x) (Syn.shift z))

ipra_subst reversalAt [subst_decoratedColumn,subst_reversal,subst_inst2,subst_pairT]
ipra_subst reversalRow [Syn.shift_subst,Syn.subst_shift,subst_reversalAt]
ipra_subst decoratedReversal [Syn.shift_subst,Syn.subst_shift,subst_reversalRow]

theorem decoratedReversal.entry (c : Γ ⊢[PRAAx] decoratedReversal f d h y b s r x z)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] reversalAt f d h y b s i j x z := by
  ipra_elim c at i with [hi] using [decoratedReversal,subst_reversalRow]
    at j with [hj] using [reversalRow,subst_reversalAt]

theorem reversalAt.pair (p : Γ ⊢[PRAAx] reversalAt f d h y b s i j x z)
    (q : Γ ⊢[PRAAx] reversalAt f d h y b s j i x z) :
    Γ ⊢[PRAAx] decoratedPair f d s.keep (opposite s).keep (packed s (opposite s))
      (packed (opposite s) s) i j (inst2 h i x) (inst2 h j x) (inst2 b i (pairT j z))
      (inst2 b j (pairT i z)) (inst2 y i x) (inst2 y j x) (pairT i (pairT j z)) := by
  dsimp only [reversalAt] at p q
  ipra_obtain ⟨wb,ci,forward⟩ := p
  ipra_obtain ⟨width,cj,backward⟩ := q
  have wd := (swapEnds₂_at s.width zero i j z).eqTrans width
  exact ipra_and [ci,decoratedColumn.swap cj,
    bijection (s := s) (t := opposite s) wb wd forward (opposite_reversal backward)]

theorem decoratedReversal.reversible (c : Γ ⊢[PRAAx] decoratedReversal f d h y b s r x z) :
    Γ ⊢[PRAAx] reversibleCounts f d h y b s.keep (opposite s).keep
      (packed s (opposite s)) (packed (opposite s) s) r x z := by
  unfold reversibleCounts reversibleRow
  ipra_enter [hi,hj] with [c] using [subst_decoratedReversal,subst_decoratedPair,subst_inst2,subst_pairT]
  exact reversalAt.pair (decoratedReversal.entry c hi hj) (decoratedReversal.entry c hj hi)

theorem normalizedCounts.symmetric_of_reversal (c : Γ ⊢[PRAAx] normalizedCounts f d h y E Z W r r K x)
    (rev : Γ ⊢[PRAAx] decoratedReversal f d h y b s r x z) :
    Γ ⊢[PRAAx] RationalSymmetricFactorization.symmetric E r :=
  normalizedCounts.symmetric c (decoratedReversal.reversible rev)

#print axioms swapEnds₂_at
#print axioms swapEnds₃_at
#print axioms decoratedColumn.swap
#print axioms opposite_image
#print axioms opposite_reversal
#print axioms decoratedReversal.entry
#print axioms reversalAt.pair
#print axioms decoratedReversal.reversible
#print axioms normalizedCounts.symmetric_of_reversal

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
