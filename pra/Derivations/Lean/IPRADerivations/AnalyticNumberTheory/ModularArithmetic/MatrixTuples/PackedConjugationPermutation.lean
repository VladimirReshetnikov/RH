import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisChange
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalRetraction

/-! # Permuting all square matrix codes by a change of basis

The two conjugations share the same parameter. Exchanging the roles
of the basis and its inverse gives the inverse permutation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes of_embeddings)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N K L : PTm n}

def conjugateData (p N K L : PTm n) := pairT (pairT p N) (pairT K L)

def conjugateBody (rev : Bool) : PTm 2 :=
  let a := fstT (var 1)
  let c := sndT (var 1)
  conjugate (fstT a) (sndT a) (if rev then sndT c else fstT c)
    (if rev then fstT c else sndT c) (var 0)

ipra_subst conjugateData

theorem conjugateBody_at (p N K L X : PTm n) :
    Γ ⊢[PRAAx] inst2 (conjugateBody false) X (conjugateData p N K L) ≐ conjugate p N K L X := by
  ipra_eval [conjugateBody,conjugateData,subst_conjugate]

theorem conjugateBody_back (p N K L X : PTm n) :
    Γ ⊢[PRAAx] inst2 (conjugateBody true) X (conjugateData p N K L) ≐ conjugate p N L K X := by
  ipra_eval [conjugateBody,conjugateData,subst_conjugate]

theorem conjugate_permutation (hp : Γ ⊢[PRAAx] le two p) (b : Γ ⊢[PRAAx] basisChange p N K L) :
    Γ ⊢[PRAAx] permutes (conjugateBody false) (conjugateBody true) (size p N N)
      (conjugateData p N K L) := by
  have u := le_trans Common.one_le_two hp
  have l := b.andE₂.andE₂
  have r := basisChange_reverse hp b
  apply of_embeddings (M := size p N N)
  · unfold embeds
    ipra_enter [hx] with [hp,u,l] using [subst_size,subst_mul,subst_unit,subst_conjugateData,subst_inst2]
    refine .andI (lt_congr (conjugateBody_at _ _ _ _ _).eqSymm (.eqRefl _) (conjugate_lt _ _ _ _ u)) ?_
    exact (congrInst2 _ (conjugateBody_at _ _ _ _ _) (.eqRefl _)).eqTrans
      ((conjugateBody_back _ _ _ _ _).eqTrans (conjugate_inverse hp l hx))
  unfold embeds
  ipra_enter [hx] with [hp,u,r] using [subst_size,subst_mul,subst_unit,subst_conjugateData,subst_inst2]
  refine .andI (lt_congr (conjugateBody_back _ _ _ _ _).eqSymm (.eqRefl _) (conjugate_lt _ _ _ _ u)) ?_
  exact (congrInst2 _ (conjugateBody_back _ _ _ _ _) (.eqRefl _)).eqTrans
    ((conjugateBody_at _ _ _ _ _).eqTrans (conjugate_inverse hp r hx))

#print axioms conjugate_permutation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
