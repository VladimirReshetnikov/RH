import IPRADerivations.Foundations.RadixUniqueness
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Foundations.RuntimeWordAppend

/-! A nonzero torsion word has a computable live nonzero coordinate.
The exact radix theorem ensures the selector works for any finite
dimension, including the vacuous base-one case. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTorusDigits

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open SourceCoefficientReductionRadix (eq_of_digits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def test : PTm 2 := eqb (digit (fstT (var 1)) (sndT (var 1)) (var 0)) zero
def first (P D w : PTm n) := Search.mu test D (pairT P w)

theorem test_at (P w i : PTm n) :
    Γ ⊢[PRAAx] inst2 test i (pairT P w) ≐ eqb (digit P w i) zero := by
  simp only [test,inst2,subst_eqb,subst_digit,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,ConciseIPRA.PTm.subst_zero]
  ipra_congr (eqb (digit (var 0) (var 1) (var 2)) zero : PTm 3)
    with [fst_pair P w,snd_pair P w,.eqRefl i] using [subst_digit]

/-- The identity word has the zero coordinate in every position. -/
theorem digit_at_zero (P j : PTm n) :
    Γ ⊢[PRAAx] digit P zero j ≐ zero := by
  unfold digit
  exact (congrAp2 remF (quo_zero _) (.eqRefl _)).eqTrans (rem_zero P)

/-- The chosen coordinate is in range and its residue is nonzero. -/
theorem found (P D w : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hw : Γ ⊢[PRAAx] lt w (pw P D)) (h0 : Γ ⊢[PRAAx] neg (w ≐ zero)) :
    let k := first P D w
    Γ ⊢[PRAAx] lt k D ⋏ le one (rem (digit P w k) P) := by
  intro k
  let y := pairT P w
  have spec := Search.search_spec (Γ := Γ) (f := test) D k y
  have live : Γ ⊢[PRAAx] lt k D := by
    refine .orE (lt_or_eq_of_le spec.andE₁) Prf.hyp0 ?_
    let Δ := (k ≐ D) :: Γ
    have stop : Δ ⊢[PRAAx] k ≐ D := Prf.hyp0
    refine .botE _ (.impE h0.wk ?_)
    have bounded0 : Δ ⊢[PRAAx] lt zero (pw P D) :=
      lt_of_le_of_lt (zero_le _) hw.wk
    refine eq_of_digits P D w zero hP.wk hw.wk bounded0 ?_
    let S (r : PTm n) := Syn.shift r
    let i : PTm (n+1) := var 0
    let Ω := lt i (S D) :: Δ.map Fm.shift
    have stopped : Ω ⊢[PRAAx] first (S P) (S D) (S w) ≐ S D := by
      simpa only [Ω,S,first,k,Fm.shift,Fm.subst_eq,Search.mu,Syn.shift,subst_ap2,subst_pairT] using
        stop.shift.wk (ψ := lt i (S D))
    have none := Search.search_minimal (f := test)
      (lt_congr (.eqRefl _) stopped.eqSymm (Prf.hyp0 : Ω ⊢[PRAAx] lt i (S D)))
    let d := digit (S P) (S w) i
    refine .orE (eq_or_ne d zero) ?_ ?_
    · rw [show Syn.shift (zero : PTm n) = zero from ConciseIPRA.PTm.subst_zero _]
      exact Prf.hyp0.eqTrans (digit_at_zero (S P) i).eqSymm
    · exact .botE _ (.impE none.wk
        ((test_at (S P) (S w) i).eqTrans (eqb_of_ne Prf.hyp0)))
  have out := (test_at P w k).eqSymm.eqTrans (Prf.impE spec.andE₂.andE₁ live)
  let d := digit P w k
  have hne : Γ ⊢[PRAAx] neg (d ≐ zero) :=
    .impI (succ_ne_zero (a := PTm.zero) ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans out.wk))
  have dsmall : Γ ⊢[PRAAx] lt d P :=
    (div_mod_at (x := quo w (pw P k)) (Common.pos_of_one_le hP)).andE₂
  have retract := LeanProofs.IPRA.Foundations.RuntimeWordAppend.remainder_small P d hP dsmall
  have hpos : Γ ⊢[PRAAx] le one d :=
    .orE (zero_or_succ d) (.botE _ (.impE hne.wk Prf.hyp0)) (Order.zero_lt_of_eq_succ Prf.hyp0)
  exact .andI live (le_congr (.eqRefl _) retract.eqSymm hpos)

#print axioms found

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTorusDigits
