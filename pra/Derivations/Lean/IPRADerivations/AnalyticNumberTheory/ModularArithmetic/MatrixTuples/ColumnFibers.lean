import IPRADerivations.Foundations.FiberComplement
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnAppend
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularPermutation

/-! # Multiplicities of vectors in a column span -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular
open SpreadKrylov (args subst_args)
open FiniteLargestFiber (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A i v : PTm n}

def fiber (p N A i v : PTm n) : PTm n :=
  count actionBody (pw p i) (args p N A zero) v

ipra_subst fiber [subst_count,subst_args]

theorem fiber_le_one (v : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le i N)
    (h : Γ ⊢[PRAAx] independent p N A zero i) :
    Γ ⊢[PRAAx] le (fiber p N A i v) one := by
  ipra_cases (lt_or_le one (fiber p N A i v)) as [big,small] with [hp,hi,h]
  · have inc := FiniteLargestFiber.ClassList.increasing actionBody _ _ v zero one (le_refl _) big
    have a := FiniteLargestFiber.ClassList.member actionBody _ _ v zero (le_of_lt big)
    have b := FiniteLargestFiber.ClassList.member actionBody _ _ v one big
    have eq := image_injective hp hi h a.andE₁ b.andE₁
      ((action_at _ _ _ _ _).eqSymm.eqTrans (a.andE₂.eqTrans
        (b.andE₂.eqSymm.eqTrans (action_at _ _ _ _ _))))
    exact lt_irrefl _ _ (lt_congr eq (.eqRefl _) inc)
  exact small

theorem zero_of_outside (h : Γ ⊢[PRAAx] outsideSpan p N A zero i v) :
    Γ ⊢[PRAAx] fiber p N A i v ≐ zero := by
  ipra_cases (lt_or_le zero (fiber p N A i v)) as [pos,z] with [h]
  · have a := FiniteLargestFiber.ClassList.member actionBody _ _ v zero pos
    exact .botE _ ((outsideSpan_at h a.andE₁).impE ((action_at _ _ _ _ _).eqSymm.eqTrans a.andE₂))
  exact le_antisymm z (zero_le _)

theorem outside_of_zero (h : Γ ⊢[PRAAx] fiber p N A i v ≐ zero) :
    Γ ⊢[PRAAx] outsideSpan p N A zero i v := by
  unfold outsideSpan neg
  ipra_enter [hu,eq] with [h] using [subst_fiber,subst_act]
  have a := FiniteLargestFiber.ClassList.listed actionBody _ _ _ _ hu ((action_at _ _ _ _ _).eqTrans eq)
  exact le_lt_absurd _ (zero_le _) (lt_congr (.eqRefl _) h a.andE₁)

#print axioms fiber_le_one
#print axioms zero_of_outside
#print axioms outside_of_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
