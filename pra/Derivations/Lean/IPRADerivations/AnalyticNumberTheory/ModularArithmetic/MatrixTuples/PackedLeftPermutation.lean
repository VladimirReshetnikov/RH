import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCopiesInverse
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalRetraction

/-! # Permuting rectangular matrices by left multiplication -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes of_embeddings)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t D E : PTm n}

def leftData (p t b D E : PTm n) := pairT (pairT p (pairT t b)) (pairT D E)

def leftPerm (rev : Bool) : PTm 2 :=
  let a := fstT (var 1)
  let t := fstT (sndT a)
  let c := sndT (var 1)
  mul (fstT a) t t (sndT (sndT a)) (if rev then sndT c else fstT c) (var 0)

ipra_subst leftData

theorem leftPerm_at (p t b D E X : PTm n) :
    Γ ⊢[PRAAx] inst2 (leftPerm false) X (leftData p t b D E) ≐ mul p t t b D X := by
  ipra_eval [leftPerm,leftData,subst_mul]

theorem leftPerm_back (p t b D E X : PTm n) :
    Γ ⊢[PRAAx] inst2 (leftPerm true) X (leftData p t b D E) ≐ mul p t t b E X := by
  ipra_eval [leftPerm,leftData,subst_mul]

theorem left_embeds (b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (r : Γ ⊢[PRAAx] mul p t t t E D ≐ unit p t) :
    Γ ⊢[PRAAx] embeds (leftPerm false) (leftPerm true) (size p t b) (size p t b)
      (leftData p t b D E) := by
  have u := le_trans Common.one_le_two hp
  unfold embeds
  ipra_enter [hx] with [hp,u,r] using [subst_size,subst_mul,subst_unit,subst_leftData,subst_inst2]
  refine .andI (lt_congr (leftPerm_at _ _ _ _ _ _).eqSymm (.eqRefl _) (mul_lt _ _ _ _ _ u)) ?_
  exact (congrInst2 _ (leftPerm_at _ _ _ _ _ _) (.eqRefl _)).eqTrans
    ((leftPerm_back _ _ _ _ _ _).eqTrans (left_restore hp r hx))

theorem left_permutation (b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (l : Γ ⊢[PRAAx] mul p t t t D E ≐ unit p t) (r : Γ ⊢[PRAAx] mul p t t t E D ≐ unit p t) :
    Γ ⊢[PRAAx] permutes (leftPerm false) (leftPerm true) (size p t b) (leftData p t b D E) := by
  have u := le_trans Common.one_le_two hp
  refine of_embeddings (left_embeds b hp r) ?_
  unfold embeds
  ipra_enter [hx] with [hp,u,l] using [subst_size,subst_mul,subst_unit,subst_leftData,subst_inst2]
  refine .andI (lt_congr (leftPerm_back _ _ _ _ _ _).eqSymm (.eqRefl _) (mul_lt _ _ _ _ _ u)) ?_
  exact (congrInst2 _ (leftPerm_back _ _ _ _ _ _) (.eqRefl _)).eqTrans
    ((leftPerm_at _ _ _ _ _ _).eqTrans (left_restore hp l hx))

#print axioms leftPerm_at
#print axioms leftPerm_back
#print axioms left_embeds
#print axioms left_permutation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
