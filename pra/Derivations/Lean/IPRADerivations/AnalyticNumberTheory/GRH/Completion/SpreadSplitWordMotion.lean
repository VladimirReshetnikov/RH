import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitOrbit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitStep

/-! The translations used in the correlation sum permute exactly
the interval of p-ary words. Their inverses and the word length
are independent of the two functionals and the group element. -/

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def radixData (p m z : PTm n) := pairT (pairT p m) z

ipra_subst radixData

private def shiftProgram (move : PTm 2 → PTm 2 → PTm 2 → PTm 2 → PTm 2 → PTm 2) :=
  let x := sndT (var 1)
  let t := fstT (sndT x)
  move (fstT t) (sndT t) (var 0) (fstT x) (fstT (var 1))

def advance : PTm 2 := shiftProgram step
def retreat : PTm 2 := shiftProgram fun p m i k j => diff p m i (scaleWord p m j k)

theorem advance_at (p m z i k j : PTm n) :
    Γ ⊢[PRAAx] inst2 advance i (pairT j (pairT k (radixData p m z))) ≐ step p m i k j := by
  unfold radixData
  ipra_eval [advance,shiftProgram,subst_step]

theorem retreat_at (p m z i k j : PTm n) :
    Γ ⊢[PRAAx] inst2 retreat i (pairT j (pairT k (radixData p m z))) ≐
      diff p m i (scaleWord p m j k) := by
  unfold radixData
  ipra_eval [retreat,shiftProgram,subst_diff,subst_scaleWord]

theorem step_perm (p m z k j : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] contract advance retreat (pw p m) (pairT j (pairT k (radixData p m z))) := by
  unfold contract boundedRange inverseLaw
  ipra_split! <;> ipra_enter [hi] with [hp] using [subst_radixData]
  · exact lt_congr (advance_at _ _ _ _ _ _).eqSymm (.eqRefl _) (step_lt _ _ _ _ _ hp)
  · exact lt_congr (retreat_at _ _ _ _ _ _).eqSymm (.eqRefl _)
      (padd_lt _ _ _ _ (le_trans Common.one_le_two hp))
  · exact (congrInst2 _ (advance_at _ _ _ _ _ _) (.eqRefl _)).eqTrans
      ((retreat_at _ _ _ _ _ _).eqTrans (step_back _ _ _ _ _ hp hi).andE₁)
  · exact (congrInst2 _ (retreat_at _ _ _ _ _ _) (.eqRefl _)).eqTrans
      ((advance_at _ _ _ _ _ _).eqTrans (step_back _ _ _ _ _ hp hi).andE₂)

theorem word_motions (p m z k : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] motions advance retreat (pw p m) p (pairT k (radixData p m z)) := by
  unfold motions
  ipra_enter [hj] with [hp] using [subst_radixData,subst_contract]
  exact step_perm _ _ _ _ _ hp

#print axioms step_perm
#print axioms word_motions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
