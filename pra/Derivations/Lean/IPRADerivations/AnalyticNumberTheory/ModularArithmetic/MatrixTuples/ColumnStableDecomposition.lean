import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnStable
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalParts
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangular
import IPRADerivations.Foundations.RadixInsert

/-! # Reading both diagonal blocks from a stable coordinate prefix -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (word_ext coef_congr)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RadixInsert (digit_zero)
open PackedRectangle (size upperPart upperPart_lt subst_upperPart lowerPart lowerPart_lt vertical
  subst_vertical vertical_radix vertical_column vertical_lt vertical_parts horizontal_eq horizontal_parts
  triangular)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m S j : PTm n}

private theorem stable_digit (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le m N)
    (h : Γ ⊢[PRAAx] stable p N S m) (hj : Γ ⊢[PRAAx] lt j m) :
    let A := upperPart p m (monus N m) m (initial p N S m)
    Γ ⊢[PRAAx] digit (pw p N) (vertical p m (monus N m) m A zero) j ≐
      digit (pw p N) (initial p N S m) j := by
  intro A
  have h1 := le_trans Common.one_le_two hp
  have hn := eq_add_of_le hm
  refine (vertical_column A zero h1 hn hj).eqTrans ?_
  refine (congrAdd (congrMul (digit_zero _ _) (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  refine (congrAdd (zero_mul _) (.eqRefl _)).eqTrans ((zero_add _).eqTrans ?_)
  refine (Foundations.WordZip.low_digit _ _ (pw_one_le h1 m) hj).eqTrans ?_
  have a := coef_congr (vertical_radix p hn).eqSymm (.eqRefl (initial p N S m)) (.eqRefl j)
  exact (congrAp2 remF a (.eqRefl _)).eqTrans (rem_of_lt (Common.pos_of_one_le (pw_one_le h1 m))
    (lt_congr (initial_digit _ hp hm hj).eqSymm (.eqRefl _) (stable_at h hj)))

theorem stable_vertical (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le m N)
    (h : Γ ⊢[PRAAx] stable p N S m) :
    let A := upperPart p m (monus N m) m (initial p N S m)
    Γ ⊢[PRAAx] vertical p m (monus N m) m A zero ≐ initial p N S m := by
  have h1 := le_trans Common.one_le_two hp
  let A := upperPart p m (monus N m) m (initial p N S m)
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      digit (Syn.shift (pw p N)) (Syn.shift (vertical p m (monus N m) m A zero)) (var 0) ≐
        digit (Syn.shift (pw p N)) (Syn.shift (initial p N S m)) (var 0)) := by
    unfold A
    ipra_enter [hj] with [hp,hm,h] using [subst_stable,subst_digit,subst_vertical,
      subst_upperPart,subst_initial]
    exact stable_digit hp hm h hj
  exact word_ext (pw_one_le h1 N) (vertical_lt _ _ _ h1 (eq_add_of_le hm))
    (initial_lt _ _ _ hp) (e.allOpen.wk.impE .hyp0)

theorem stable_triangular (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (hm : Γ ⊢[PRAAx] le m N) (h : Γ ⊢[PRAAx] stable p N S m) :
    let t := monus N m
    let R := quo (code p N S) (size p N m)
    let A := upperPart p m t m (initial p N S m)
    let Z := upperPart p m t t R
    let T := lowerPart p m t t R
    Γ ⊢[PRAAx] lt A (size p m m) ⋏ lt T (size p t t) ⋏
      code p N S ≐ triangular p N m t A Z T := by
  have h1 := le_trans Common.one_le_two hp
  have e := eq_add_of_le hm
  have a := horizontal_parts h1 e (code_lt S hp hn)
  refine .andI (upperPart_lt _ _ _ _ h1) (.andI (lowerPart_lt _ _ _ _ h1) ?_)
  exact a.andE₂.andE₂.eqSymm.eqTrans (horizontal_eq _ _ _ (stable_vertical hp hm h).eqSymm
    (vertical_parts h1 e a.andE₂.andE₁).eqSymm)

#print axioms stable_vertical
#print axioms stable_triangular

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
