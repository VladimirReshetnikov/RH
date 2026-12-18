import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularBuild

/-! The identity tuple has the coordinate vectors as columns.
It fixes every bounded vector at each place. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def basisBody : PTm 2 := unitVector (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)

def identity (p N s : PTm n) := build basisBody p N s zero

ipra_subst identity

theorem basis_at (p N l j : PTm n) :
    Γ ⊢[PRAAx] inst2 basisBody j (args p N zero l) ≐ unitVector p N j := by
  unfold args
  ipra_eval [basisBody,subst_unitVector]

theorem identity_lt (p N s : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lt (identity p N s) (volume p N s) := build_lt _ _ _ _ _ hp hn

theorem identity_column (p N s l j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] column p N (identity p N s) l j ≐ unitVector p N j := by
  have e := basis_at (Γ := Γ) p N l j
  exact (build_column _ _ _ _ _ _ _ hp hl hj
    (lt_congr e.eqSymm (.eqRefl _) (unit_lt _ _ _ hp))).eqTrans e

theorem identity_cell (p N s l i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell p N (identity p N s) l i j ≐ eqb i j := by
  refine (build_cell basisBody p N s zero l i j hp hl hi hj).eqTrans ?_
  ipra_rw [basis_at,unit_digit _ _ _ _ hp hi] using [subst_digit,subst_unitVector]
  exact congrMonus (.eqRefl _) (add_comm _ _)

theorem identity_row (p N s l u i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rowValue p N (identity p N s) l u i ≐ digit p u i := by
  refine Prf.eqTrans ?_ ((sum_delta vectorDigit (x := pairT p u) hi).eqTrans (coordinates_at _ _ _))
  unfold rowValue
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hp,hl,hi] using [subst_rowData,subst_identity]
  ipra_rw [factor_at,identity_cell _ _ _ _ _ _ hp hl hi hj,delta_at,coordinates_at]
    using [subst_inst2,subst_digit,subst_cell,subst_identity]

theorem identity_action (p N s l u : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hu : Γ ⊢[PRAAx] lt u (pw p N)) :
    Γ ⊢[PRAAx] act p N (identity p N s) l u ≐ u := by
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift p) (Syn.shift (act p N (identity p N s) l u)) (var 0) ≐
      digit (Syn.shift p) (Syn.shift u) (var 0)) := by
    ipra_enter [hi] with [hp,hl] using [subst_digit,subst_act,subst_identity]
    refine (act_digit _ _ _ _ _ _ hp hi).eqTrans
      ((congrAp2 remF (identity_row _ _ _ _ _ _ hp hl hi) (.eqRefl _)).eqTrans ?_)
    exact (Division.div_mod_of_lt (Common.pos_of_two_le hp) (Euler.rem_lt hp _)).andE₂
  exact word_ext (le_trans Common.one_le_two hp) (act_lt _ _ _ _ _ hp) hu (e.allOpen.wk.impE .hyp0)

#print axioms identity_lt
#print axioms identity_column
#print axioms identity_cell
#print axioms identity_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
