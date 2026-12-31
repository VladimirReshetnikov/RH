import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationParts
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Foundations.FiniteLargestFiber

/-! # Retaining the original index as a weight argument

After a permutation the observed label can be read in the new order.
A coefficient attached to the original index must instead be read
at the inverse image. The weight may depend jointly on both inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalPermutationSum

open_ipra
open LeanProofs.IPRA.Foundations.FiniteLargestFiber (count count_at classBody class_body_at)
open GaussianRationalPermutationSum (inverse_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q f g : PTm 2} {N x y z : PTm n}

def atIndex (W : PTm 3) (g : PTm 2) : PTm 2 :=
  inst3 W (var 0) (inst2 g (var 0) (fstT (var 1))) (sndT (var 1))

def atImage (W : PTm 3) (q f : PTm 2) : PTm 2 :=
  let i := var 0
  let a := sndT (var 1)
  inst3 W (inst2 q i (fstT (var 1))) (inst2 f i (fstT a)) (sndT a)

theorem atIndex_at (W : PTm 3) (g : PTm 2) (i y a : PTm n) :
    Γ ⊢[PRAAx] inst2 (atIndex W g) i (pairT y a) ≐ inst3 W i (inst2 g i y) a := by
  ipra_eval! [atIndex,subst_inst3,subst_inst2]

theorem atImage_at (W : PTm 3) (q f : PTm 2) (i z x a : PTm n) :
    Γ ⊢[PRAAx] inst2 (atImage W q f) i (pairT z (pairT x a)) ≐
      inst3 W (inst2 q i z) (inst2 f i x) a := by
  ipra_eval! [atImage,subst_inst3,subst_inst2]

theorem reindex_weights (W : PTm 3) (a : PTm n)
    (perm : Γ ⊢[PRAAx] permutes p q N z) (eq : Γ ⊢[PRAAx] reindexes f g p N x y z) :
    Γ ⊢[PRAAx] reindexes (atImage W q f) (atIndex W g) p N (pairT z (pairT x a)) (pairT y a) z := by
  unfold reindexes
  ipra_enter [hi] with [perm,eq] using [subst_permutes,subst_reindexes,subst_inst2,subst_pairT]
  exact (atImage_at _ _ _ _ _ _ _).eqTrans
    ((congrInst3 W (inverse_at _ _ _ _ _ perm.andE₂.andE₂.andE₁ hi)
      (reindex_at eq hi) (.eqRefl _)).eqTrans (atIndex_at _ _ _ _ _).eqSymm)

theorem count_reindexed (j : PTm n)
    (perm : Γ ⊢[PRAAx] permutes p q N z) (eq : Γ ⊢[PRAAx] reindexes f g p N x y z) :
    Γ ⊢[PRAAx] count f N x j ≐ count g N y j := by
  refine (count_at f N x j).eqTrans (Prf.eqTrans ?_ (count_at g N y j).eqSymm)
  refine sum_natural (f := classBody f) (g := classBody g) perm ?_
  unfold reindexes
  ipra_enter [hi] with [eq] using [subst_reindexes,subst_inst2,subst_pairT]
  exact (class_body_at _ _ _ _).eqTrans
    ((Common.congrEqb (reindex_at eq hi) (.eqRefl _)).eqTrans (class_body_at _ _ _ _).eqSymm)

#print axioms count_reindexed
#print axioms atIndex_at
#print axioms atImage_at
#print axioms reindex_weights

end LeanProofs.IPRA.Analysis.RationalPermutationSum
