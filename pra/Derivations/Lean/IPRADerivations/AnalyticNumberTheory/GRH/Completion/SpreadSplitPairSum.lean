import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitStepTrace

/-! Adding two matrix tuples adds their trace pairings modulo p.
This is the unit-scalar case of the affine law for columns. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem step_one (p N u v : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] plusWord p N u v ≐ step p N u v one := by
  have pos := le_trans Common.one_le_two hp
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift p) (Syn.shift (plusWord p N u v)) (var 0) ≐
      digit (Syn.shift p) (Syn.shift (step p N u v one)) (var 0)) := by
    ipra_enter [hi] with [hp] using [subst_plusWord,subst_step,subst_digit]
    refine (padd_coef _ _ _ _ (le_trans Common.one_le_two hp) hi).eqTrans ?_
    refine Prf.eqTrans ?_ (read_step _ _ _ _ _ _ hp hi).eqSymm
    exact congrAp2 remF (congrAdd (.eqRefl _) (one_mul _).eqSymm) (.eqRefl _)
  exact word_ext pos (padd_lt _ _ _ _ pos) (step_lt _ _ _ _ _ hp) (e.allOpen.wk.impE .hyp0)

theorem pair_sum (p N s a u v : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] tracePair p N s a (addTuples p N s u v) ≐
      rem (tracePair p N s a u + tracePair p N s a v) p := by
  refine (trace_step p N s a _ u v one hp ?_).eqTrans ?_
  · unfold matrixSteps columnSteps
    ipra_enter [hl,hi] with [hp] using [subst_addTuples,subst_column,subst_step]
    exact (add_column _ _ _ _ _ _ _ hp hl hi).eqTrans (step_one _ _ _ _ hp)
  · exact congrAp2 remF (congrAdd (.eqRefl _) (one_mul _)) (.eqRefl _)

theorem offset_step (p b u v j : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] rem (b + rem (u+j*v) p) p ≐ rem (rem (b+u) p + v*j) p := by
  have pos := Common.pos_of_two_le hp
  refine (rem_add_congr pos (.eqRefl _) (rem_rem' _ pos)).eqTrans ?_
  refine Prf.eqTrans ?_ (rem_add_congr pos (rem_rem' _ pos) (.eqRefl _)).eqSymm
  exact congrAp2 remF (by ipra_ring) (.eqRefl _)

#print axioms pair_sum
#print axioms offset_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
