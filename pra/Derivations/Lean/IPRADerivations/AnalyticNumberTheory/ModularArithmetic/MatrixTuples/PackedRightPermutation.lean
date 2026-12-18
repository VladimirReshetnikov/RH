import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRightUnits
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalRetraction

/-! # Permuting rectangular matrices by right multiplication -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes of_embeddings)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p b t D E : PTm n}

def rightData (p b t D E : PTm n) := pairT (pairT p (pairT b t)) (pairT D E)

def rightPerm (rev : Bool) : PTm 2 :=
  let a := fstT (var 1)
  let t := sndT (sndT a)
  let c := sndT (var 1)
  mul (fstT a) (fstT (sndT a)) t t (var 0) (if rev then sndT c else fstT c)

ipra_subst rightData

theorem rightPerm_at (p b t D E X : PTm n) :
    Γ ⊢[PRAAx] inst2 (rightPerm false) X (rightData p b t D E) ≐ mul p b t t X D := by
  ipra_eval [rightPerm,rightData,subst_mul]

theorem rightPerm_back (p b t D E X : PTm n) :
    Γ ⊢[PRAAx] inst2 (rightPerm true) X (rightData p b t D E) ≐ mul p b t t X E := by
  ipra_eval [rightPerm,rightData,subst_mul]

theorem right_permutation (b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (l : Γ ⊢[PRAAx] mul p t t t D E ≐ unit p t) (r : Γ ⊢[PRAAx] mul p t t t E D ≐ unit p t) :
    Γ ⊢[PRAAx] permutes (rightPerm false) (rightPerm true) (size p b t) (rightData p b t D E) := by
  have u := le_trans Common.one_le_two hp
  apply of_embeddings (M := size p b t)
  · unfold embeds
    ipra_enter [hx] with [hp,u,l] using [subst_size,subst_mul,subst_unit,subst_rightData,subst_inst2]
    refine .andI (lt_congr (rightPerm_at _ _ _ _ _ _).eqSymm (.eqRefl _) (mul_lt _ _ _ _ _ u)) ?_
    exact (congrInst2 _ (rightPerm_at _ _ _ _ _ _) (.eqRefl _)).eqTrans
      ((rightPerm_back _ _ _ _ _ _).eqTrans (mul_restore hp l hx))
  unfold embeds
  ipra_enter [hx] with [hp,u,r] using [subst_size,subst_mul,subst_unit,subst_rightData,subst_inst2]
  refine .andI (lt_congr (rightPerm_back _ _ _ _ _ _).eqSymm (.eqRefl _) (mul_lt _ _ _ _ _ u)) ?_
  exact (congrInst2 _ (rightPerm_back _ _ _ _ _ _) (.eqRefl _)).eqTrans
    ((rightPerm_at _ _ _ _ _ _).eqTrans (mul_restore hp r hx))

#print axioms right_permutation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
