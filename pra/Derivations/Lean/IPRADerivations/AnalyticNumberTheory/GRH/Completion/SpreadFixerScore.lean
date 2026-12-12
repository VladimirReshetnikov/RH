import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadFixerChoice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadFixerAbsorption

/-! Final comparison for the finite maximizer. The empty assignment
has the unrestricted mass. Either the selected fixer's entire score
is bounded by the main term, or an open-locus estimate is available
and its complement costs at most one part in b⁴. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerScore

open_ipra
open SpreadMinorBudget (scale)
open SpreadResidueCount (total restrict)
open SpreadFixerChoice (mass cost choice baseline)
open SpreadFixerAbsorption (remainder estimate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def multiplier (rank : PTm 2) (b k z i F : PTm n) :=
  F*pw (scale b k) (inst2 rank i z)

def empty (f : PTm 2) (G z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶ inst2 f (var 0) (pairT zero (Syn.shift z)) ≐ one)

def terminal (w f rank : PTm 2) (G b k y z i F A : PTm n) :=
  le (multiplier rank b k z i F*mass w f G y z i) A

def opened (w f rank closed : PTm 2) (G b k y z i u F A : PTm n) :=
  le (pw b (num 4)*(multiplier rank b k z i F*
    total (restrict w f) (remainder closed) G (pairT y (pairT i z)) u))
    ((pw b (num 4)+num 4)*A)

def small (w f closed : PTm 2) (G b y z i u : PTm n) :=
  le (pw b (num 4)*total (restrict w f) closed G (pairT y (pairT i z)) u) (mass w f G y z i)

ipra_subst multiplier
ipra_subst empty [Syn.subst_shift,Syn.shift_subst]
ipra_subst terminal
ipra_subst opened
ipra_subst small

theorem first (w f rank : PTm 2) (G b k y z i F A : PTm n)
    (h : Γ ⊢[PRAAx] terminal w f rank G b k y z i F A) :
    Γ ⊢[PRAAx] le (pw b (num 4)*(multiplier rank b k z i F*mass w f G y z i))
      ((pw b (num 4)+num 9)*A) := by
  unfold terminal at h
  ipra_le 𝔞 (pw b (num 4))*sl h + 9*𝔞 A

theorem finish (w f rank closed : PTm 2) (I G b k y z i u F A : PTm n)
    (hb : Γ ⊢[PRAAx] le (num 3) b)
    (base : Γ ⊢[PRAAx] empty f G z)
    (sel : Γ ⊢[PRAAx] i ≐ choice w f rank I G (scale b k) y z)
    (cases : Γ ⊢[PRAAx] terminal w f rank G b k y z i F A ⋎
      (opened w f rank closed G b k y z i u F A ⋏ small w f closed G b y z i u)) :
    Γ ⊢[PRAAx] le (pw b (num 4)*(F*ap2 (sumF w) G y)) ((pw b (num 4)+num 9)*A) := by
  have hs : Γ ⊢[PRAAx] le one (scale b k) := pw_one_le (by ipra_le! with [hb]) _
  have c : Γ ⊢[PRAAx] le (ap2 (sumF w) G y) (cost w f rank G (scale b k) y z i) := by
    ipra_rw [sel] using [SpreadFixerChoice.subst_cost,SpreadMinorBudget.subst_scale,SpreadFixerChoice.subst_choice]
    exact baseline _ _ _ _ _ _ _ _ hs base
  have bound : Γ ⊢[PRAAx] le (F*ap2 (sumF w) G y)
      (multiplier rank b k z i F*mass w f G y z i) :=
    le_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm (mul_le_mul_left F c)
  refine le_trans (mul_le_mul_left _ bound) (.orE cases (first _ _ _ _ _ _ _ _ _ _ _ .hyp0) ?_)
  exact estimate (restrict w f) closed G (pairT y (pairT i z)) u _ _ _ hb.wk
    Prf.hyp0.andE₁ Prf.hyp0.andE₂

#print axioms finish

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerScore
