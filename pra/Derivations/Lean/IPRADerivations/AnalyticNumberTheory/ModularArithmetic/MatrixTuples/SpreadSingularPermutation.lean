import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularPreimage

/-! Use the two inverse laws in the finite permutation API.
The map has values in range even on inputs outside the
vector space. The inverse laws only concern vector words. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)
open LeanProofs.IPRA.Permutation (rangeAll invAll retAll subst_invAll subst_retAll)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def actionBody : PTm 2 :=
  let a := var 1
  act (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a)) (var 0)

def inverseBody : PTm 2 :=
  let a := var 1
  preimage (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a)) (var 0)

theorem action_at (p N w l u : PTm n) :
    Γ ⊢[PRAAx] inst2 actionBody u (args p N w l) ≐ act p N w l u := by
  unfold args
  ipra_eval [actionBody,subst_act]

theorem inverse_at (p N w l y : PTm n) :
    Γ ⊢[PRAAx] inst2 inverseBody y (args p N w l) ≐ preimage p N w l y := by
  unfold args
  ipra_eval [inverseBody,subst_preimage]

def permutes (p N w l : PTm n) :=
  let z := args p N w l
  rangeAll actionBody (pw p N) z ⋏ invAll actionBody inverseBody (pw p N) z ⋏
    retAll actionBody inverseBody (pw p N) z

ipra_subst permutes [subst_invAll,subst_retAll,Fermat.subst_up_shift',Syn.up]

theorem permutation (p N w l : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] regularAt p N w l) : Γ ⊢[PRAAx] permutes p N w l := by
  unfold permutes rangeAll invAll retAll
  refine .andI ?_ (.andI ?_ ?_)
  · ipra_enter [] with [hp] using [subst_args]
    exact lt_congr (action_at _ _ _ _ _).eqSymm (.eqRefl _) (act_lt _ _ _ _ _ hp)
  · ipra_enter [hy] with [hp,a] using [subst_args,subst_regularAt]
    ipra_rw [inverse_at,action_at] using [subst_inst2,subst_preimage]
    exact surjective _ _ _ _ _ hp a hy
  · ipra_enter [hu] with [hp,a] using [subst_args,subst_regularAt]
    ipra_rw [action_at,inverse_at] using [subst_inst2,subst_act]
    exact recover _ _ _ _ _ hp a hu

theorem return_value (p N w l u : PTm n) (a : Γ ⊢[PRAAx] permutes p N w l)
    (hu : Γ ⊢[PRAAx] lt u (pw p N)) :
    Γ ⊢[PRAAx] preimage p N w l (act p N w l u) ≐ u := by
  have r := a.andE₂.andE₂
  ipra_rw [← inverse_at,← action_at] using [subst_inst2,subst_act]
  ipra_elim r at u with [hu] using [retAll,subst_inst2]

theorem kernel_image (p N w l u : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] vanishes p N w l u ≐ one) :
    Γ ⊢[PRAAx] act p N w l u ≐ act p N w l zero := by
  have hall : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift p) (Syn.shift (act p N w l u)) (var 0) ≐
      digit (Syn.shift p) (Syn.shift (act p N w l zero)) (var 0)) := by
    ipra_enter [hi] with [hp,h] using [subst_digit,subst_act,subst_vanishes]
    exact ((act_digit _ _ _ _ _ _ hp hi).eqTrans (read_row _ _ _ _ _ _ h hi)).eqTrans
      ((act_digit _ _ _ _ _ _ hp hi).eqTrans (zero_row _ _ _ _ _ hp)).eqSymm
  exact word_ext (le_trans Common.one_le_two hp) (act_lt _ _ _ _ _ hp) (act_lt _ _ _ _ _ hp)
    (hall.allOpen.wk.impE .hyp0)

theorem regular_of_permutation (p N w l : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] permutes p N w l) : Γ ⊢[PRAAx] regularAt p N w l := by
  unfold regularAt
  ipra_enter [hu,h] with [hp,a] using [subst_vanishes,subst_permutes]
  have e := kernel_image _ _ _ _ _ hp h
  have v := return_value _ _ _ _ _ a hu
  ipra_rw [e] at v using [subst_preimage]
  exact v.eqSymm.eqTrans (return_value _ _ _ _ _ a (zero_lt_pw (le_trans Common.one_le_two hp) _))

#print axioms permutation
#print axioms kernel_image
#print axioms regular_of_permutation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
