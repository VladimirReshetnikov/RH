import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveDeterminant
import IPRADerivations.Combinatorics.WeightedTests.SpreadMinorUnion

/-! Leading-minor and non-open contributions to the reference
second moment of a unitary translate family. The integer allowance
is the quotient of that moment by the stabilizer factor b^(6k). -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLeadingMinor

open_ipra
open SpreadGramEntries (Coordinates)
open SpreadTranslatedTable (reference)
open SpreadTranslatedUnitary (action recorded subst_action subst_recorded)
open SpreadPositiveWeight (coefficient)
open SpreadPositiveOrbit (residue singular_mass)
open SpreadResidueSingular (rank_drop)
open SpreadResidueCount (total)
open SpreadMinorUnion (covers paid)
open SpreadMinorBudget (admissible allowance field dimensions charge reserve subst_admissible)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def moment (C : Coordinates) (G d y : PTm n) :=
  ap2 (sumF (reference C)) (d*(G*d)) y

def minor (C : Coordinates) (p D X Y K bad : PTm 2) (G d y b q k r z l : PTm n) :=
  residue C p D X Y K G (pw q l) (pw q r) q y (pairT l z)
    (allowance b k (moment C G d y)) ⋏
  rank_drop K bad G (pw q l) q (pairT l z)

def family (C : Coordinates) (p D X Y K bad : PTm 2) (G d y b q k m r z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ minor C p D X Y K bad
    (Syn.shift G) (Syn.shift d) (Syn.shift y) (Syn.shift b) (Syn.shift q)
    (Syn.shift k) (Syn.shift r) (Syn.shift z) (var 0))

ipra_subst moment
ipra_subst minor
ipra_subst family [Syn.subst_shift,Syn.shift_subst]

variable (C : Coordinates) (T : PTm 3) (p inv U D X Y K bad : PTm 2)
  (G L d y R b q k m r z : PTm n)
  (panel : Γ ⊢[PRAAx] recorded C T G L d y R)
  (act : Γ ⊢[PRAAx] action T p inv U G L d y)
  (hL : Γ ⊢[PRAAx] le one L) (hd : Γ ⊢[PRAAx] le one d)
  (a : Γ ⊢[PRAAx] admissible b q k m r)

include panel act hL hd a

theorem leading_minor (l : PTm n) (hl : Γ ⊢[PRAAx] lt l m)
    (h : Γ ⊢[PRAAx] minor C p D X Y K bad G d y b q k r z l) :
    Γ ⊢[PRAAx] le (pw b (num 10)*total (coefficient C) bad G y (pairT l z))
      (num 3*moment C G d y) := by
  have f := (field _ _ _ _ _ a).andE₂
  have e := dimensions _ _ _ _ _ _ a hl
  refine charge _ _ _ _ _ _ _ _ a hl ?_
  exact singular_mass C T p inv U D X Y K G L d y R (pw q l) (pw q r) q (pairT l z) _
    panel act hL hd bad (reserve b k l) (pw_one_le (le_trans Common.one_le_two f) l) f
    e.andE₁ e.andE₂.andE₁ h.andE₁ h.andE₂

theorem not_open (closed : PTm 2)
    (h : Γ ⊢[PRAAx] family C p D X Y K bad G d y b q k m r z)
    (c : Γ ⊢[PRAAx] covers bad closed G m z) :
    Γ ⊢[PRAAx] le (pw b (num 4)*total (coefficient C) closed G y z) (moment C G d y) := by
  refine SpreadMinorUnion.union _ _ _ _ _ _ _ _ _ _ _ _ a c ?_
  unfold paid
  ipra_enter [hl] with [panel,act,hL,hd,a] using
    [SpreadResidueCount.subst_total,subst_moment,subst_recorded,subst_action,subst_admissible]
  exact leading_minor C T p inv U D X Y K bad _ _ _ _ _ _ _ _ _ _ _
    panel act hL hd a _ hl (h.allOpen.wk.impE hl)

#print axioms leading_minor
#print axioms not_open

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLeadingMinor
