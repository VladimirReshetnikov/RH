import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadFixerClosed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadFixerScore
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLeadingMinor

/-! Reduction of the Gaussian second moment to the maximal fixer's
terminal estimate or its open-locus estimate. The finite maximizer
and the stabilizer allowances are computed from the same panel. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerReduction

open_ipra
open SpreadGramEntries (Coordinates)
open SpreadTranslatedUnitary (recorded action)
open SpreadPositiveWeight (coefficient)
open SpreadMinorBudget (admissible scale)
open SpreadFixerExtension (peak)
open SpreadFixerGram (cosets)
open SpreadFixerClosed (family)
open SpreadFixerScore (terminal opened empty)
open SpreadMinorUnion (covers)
open SpreadLeadingMinor (moment)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def proper (C : Coordinates) (p f c rank a e D X Y K bad closed : PTm 2)
    (I G y z i J b k m r q u F A : PTm n) :=
  le one J ⋏ cosets p f c G J y (pairT i z) ⋏
    family p f rank a e D X Y K bad I G q m r y z i u ⋏ covers bad closed G m u ⋏
    opened (coefficient C) f rank closed G b k y z i u F A

def caseAt (C : Coordinates) (p f c rank a e D X Y K bad closed : PTm 2)
    (I G y z i J b k m r q u F A : PTm n) :=
  terminal (coefficient C) f rank G b k y z i F A ⋎
    proper C p f c rank a e D X Y K bad closed I G y z i J b k m r q u F A

ipra_subst proper
ipra_subst caseAt

variable (C : Coordinates) (T : PTm 3) (p inv U f c rank a e D X Y K bad closed : PTm 2)
  (I G L d y R z J b k m r q u F A : PTm n)
  (panel : Γ ⊢[PRAAx] recorded C T G L d y R)
  (act : Γ ⊢[PRAAx] action T p inv U G L d y)
  (hL : Γ ⊢[PRAAx] le one L) (hd : Γ ⊢[PRAAx] le one d)
  (adm : Γ ⊢[PRAAx] admissible b q k m r)
  (base : Γ ⊢[PRAAx] empty f G z)

include panel act hL hd adm base

theorem selected (i : PTm n) (sel : Γ ⊢[PRAAx] i ≐ peak (coefficient C) f rank I G b k y z)
    (cases : Γ ⊢[PRAAx] caseAt C p f c rank a e D X Y K bad closed I G y z i J b k m r q u F A) :
    Γ ⊢[PRAAx] le (pw b (num 4)*(F*moment C G d y)) ((pw b (num 4)+num 9)*A) := by
  have ht := SpreadPositiveWeight.total C G d y panel.andE₁ panel.andE₂.andE₂.andE₁
  refine le_congr (congrMul (.eqRefl _) (congrMul (.eqRefl _) ht)) (.eqRefl _)
    (SpreadFixerScore.finish (coefficient C) f rank closed I G b k y z i u F A adm.andE₁ base sel ?_)
  refine .orE cases (.orI₁ .hyp0) (.orI₂ ?_)
  let P := proper C p f c rank a e D X Y K bad closed I G y z i J b k m r q u F A
  have v : P :: Γ ⊢[PRAAx] P := .hyp0
  have h := v.andE₂.andE₂
  refine .andI h.andE₂.andE₂ ?_
  exact SpreadFixerClosed.bound C T p inv U f c rank a e D X Y K bad I G L d y R z i J b k m r q u
    (.andI panel.wk (.andI act.wk (.andI hL.wk (.andI hd.wk (.andI v.andE₁ v.andE₂.andE₁)))))
    adm.wk sel.wk closed h.andE₁ h.andE₂.andE₁

theorem second_moment
    (cases : Γ ⊢[PRAAx] caseAt C p f c rank a e D X Y K bad closed I G y z
      (peak (coefficient C) f rank I G b k y z) J b k m r q u F A) :
    Γ ⊢[PRAAx] le (pw b (num 4)*(F*moment C G d y)) ((pw b (num 4)+num 9)*A) :=
  selected C T p inv U f c rank a e D X Y K bad closed I G L d y R z J b k m r q u F A
    panel act hL hd adm base _ (.eqRefl _) cases

#print axioms second_moment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerReduction
