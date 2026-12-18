import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularAction
import IPRADerivations.Core.Pigeonhole

/-! Compute the preimage of a target word by putting it first in
the list of images. A collision among two later entries would
contradict injectivity. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)
open LeanProofs.IPRA.Pigeonhole (phpI phpJ pigeonhole)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def prepend (p N w l y j : PTm n) := cut j one y (act p N w l (pred j))

ipra_subst prepend [subst_cut,subst_act]

def prependBody : PTm 2 :=
  let a := fstT (var 1)
  prepend (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (sndT (var 1)) (var 0)

theorem prepend_at (p N w l y j : PTm n) :
    Γ ⊢[PRAAx] inst2 prependBody j (rowData p N w l y) ≐ prepend p N w l y j := by
  unfold rowData args
  ipra_eval [prependBody,subst_prepend]

theorem prepend_lt (p N w l y j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hy : Γ ⊢[PRAAx] lt y (pw p N)) :
    Γ ⊢[PRAAx] lt (prepend p N w l y j) (pw p N) := by
  ipra_cases (lt_or_le j one) as [early,late] with [hp,hy]
  · exact lt_congr (cut_before _ _ early).eqSymm (.eqRefl _) hy
  · exact lt_congr (cut_after _ _ late).eqSymm (.eqRefl _) (act_lt _ _ _ _ _ hp)

theorem prepend_range (p N w l y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hy : Γ ⊢[PRAAx] lt y (pw p N)) :
    Γ ⊢[PRAAx] Permutation.rangeAll prependBody (pw p N) (rowData p N w l y) := by
  unfold Permutation.rangeAll
  ipra_enter [] with [hp,hy] using [subst_rowData]
  exact lt_congr (prepend_at _ _ _ _ _ _).eqSymm (.eqRefl _) (prepend_lt _ _ _ _ _ _ hp hy)

def preimage (p N w l y : PTm n) := pred (phpJ prependBody (pw p N) (rowData p N w l y))

ipra_subst preimage [phpJ,Search.mu,subst_ap2,subst_rowData]

theorem surjective (p N w l y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] regularAt p N w l) (hy : Γ ⊢[PRAAx] lt y (pw p N)) :
    Γ ⊢[PRAAx] lt (preimage p N w l y) (pw p N) ⋏ act p N w l (preimage p N w l y) ≐ y := by
  let i := phpI prependBody (pw p N) (rowData p N w l y)
  let j := phpJ prependBody (pw p N) (rowData p N w l y)
  ipra_rcases pigeonhole (prepend_range _ _ _ _ _ hp hy) as ⟨hi,hj,e⟩
  have pos := le_trans (Common.one_le_succ _) hi
  have fit : Γ ⊢[PRAAx] lt (pred j) (pw p N) := le_congr (Common.pos_of_one_le pos) (.eqRefl _) hj
  have h : Γ ⊢[PRAAx] prepend p N w l y i ≐ act p N w l (pred j) :=
    (prepend_at _ _ _ _ _ _).eqSymm.eqTrans (e.eqTrans ((prepend_at _ _ _ _ _ _).eqTrans (cut_after _ _ pos)))
  refine .andI fit ?_
  ipra_cases (lt_or_le i one) as [early,late] with [hp,a,hi,hj,pos,fit,h]
  · exact h.eqSymm.eqTrans (cut_before _ _ early)
  · have pi := Common.pos_of_one_le late
    have f : _ ⊢[PRAAx] lt (pred i) (pw p N) :=
      le_congr pi (.eqRefl _) (le_trans (le_of_lt hi) hj)
    have d := injective _ _ _ _ _ _ hp a f fit ((cut_after _ _ late).eqSymm.eqTrans h)
    have ij := pi.eqTrans ((congrSucc d).eqTrans (Common.pos_of_one_le pos).eqSymm)
    exact lt_irrefl j _ (lt_congr ij (.eqRefl _) hi)

theorem recover (p N w l u : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] regularAt p N w l) (hu : Γ ⊢[PRAAx] lt u (pw p N)) :
    Γ ⊢[PRAAx] preimage p N w l (act p N w l u) ≐ u := by
  have e := surjective _ _ _ _ _ hp a (act_lt p N w l u hp)
  exact injective _ _ _ _ _ _ hp a e.andE₁ hu e.andE₂

#print axioms prepend_range
#print axioms surjective
#print axioms recover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
