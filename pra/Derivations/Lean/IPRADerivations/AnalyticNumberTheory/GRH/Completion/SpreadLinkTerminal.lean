import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkIdentityWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkDimensions
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkReduction

/-! The scalar-coset charge for all places from the source and
target dimensions, bounded scalar labels, and the first-moment
deviation test. The two remaining inequalities at the full fixer
concern only the nonscalar links and their approximation error. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkTerminal

open_ipra
open SpreadGramEntries (Coordinates)
open SpreadTranslatedUnitary (recorded)
open SpreadLinkRatio (dimensions room)
open SpreadLinkYoung (deviation_test identity_weight)
open SpreadLinkLabels (labels price)
open SpreadLinkPayment (main)
open SpreadLinkScalar (amount)
open SpreadFixerScore (multiplier)
open SpreadRamifiedBudget (accuracy)
open SpreadTranslatedMoment (fourth)
open SpreadLinkReduction (Tables)
open SpreadLinkFixer (all_places residual)
open SpreadLinkEnergy (energy)
open SpreadFixerAbsorption (remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem combine (G d A R P s w : PTm n)
    (terms : Γ ⊢[PRAAx] le (num 4*P*s) (G*d))
    (value : Γ ⊢[PRAAx] le w (two*A*A*A*A*d*fourth R)) :
    Γ ⊢[PRAAx] le (two*(P*(s*w))) (main G d A A R) := by
  unfold main
  ipra_le 2*𝔞 P*𝔞 s*sl value + 𝔞 A*𝔞 A*𝔞 A*𝔞 A*𝔞 d*𝔞 (fourth R)*sl terms

def inputs (t : Tables) (save load : PTm 2)
    (G d L B b M N k f ρ H C X Y W z i u x : PTm n) :=
  le (num 5) k ⋏ le one f ⋏ le (inst2 t.rank i z) f ⋏ le (pw b (num 19)) M ⋏ le M (pw b (num 23)) ⋏
    dimensions G d L B b M N k f ρ H C X Y W ⋏
    labels save load t.fixer t.scalar (pw M f*B) G (pairT i z) u x

ipra_subst inputs

theorem scalar_cost (V : Coordinates) (S : PTm 3) (t : Tables) (save load : PTm 2)
    (G D d y R L B b M N k f ρ H C X Y W z i u x : PTm n)
    (rows : Γ ⊢[PRAAx] recorded V S G D d y R)
    (hd : Γ ⊢[PRAAx] le one d) (hb : Γ ⊢[PRAAx] le (num 9) b)
    (test : Γ ⊢[PRAAx] deviation_test S D d y b)
    (a : Γ ⊢[PRAAx] inputs t save load G d L B b M N k f ρ H C X Y W z i u x) :
    Γ ⊢[PRAAx] le (two*(multiplier t.rank b k z i L*amount V t.fixer t.scalar G y (pairT i z) u))
      (main G d (accuracy b) (accuracy b) R) := by
  unfold inputs at a
  ipra_rcases a as ⟨hk,hf,hr,lower,upper,dims,lab⟩
  have space := room _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by ipra_le! with [hb]) lower dims
  exact combine _ _ _ _ _ _ _
    (price save load t.fixer t.scalar t.rank G d L b k f M B i z u x hb hk hf hr upper space lab)
    (identity_weight V S G D d y R b rows hd hb test)

theorem all_at (V : Coordinates) (S : PTm 3) (t : Tables) (save load : PTm 2)
    (G D d y R L B b M N k f ρ H C X Y W z i u x : PTm n)
    (rows : Γ ⊢[PRAAx] recorded V S G D d y R)
    (hd : Γ ⊢[PRAAx] le one d) (hb : Γ ⊢[PRAAx] le (num 9) b)
    (test : Γ ⊢[PRAAx] deviation_test S D d y b)
    (a : Γ ⊢[PRAAx] inputs t save load G d L B b M N k f ρ H C X Y W z i u x) :
    let P := multiplier t.rank b k z i L
    let A := main G d (accuracy b) (accuracy b) R
    (Γ ⊢[PRAAx] le (num 8*(P*energy t.link t.fixer (remainder t.scalar) G y (pairT i z) u)) A) →
    (Γ ⊢[PRAAx] residual V t.link t.fixer t.scalar G y (pairT i z) u P b A) →
    (Γ ⊢[PRAAx] all_places V t.link t.fixer t.scalar G y (pairT i z) u P b A) := by
  intro P A links err
  exact .andI (scalar_cost V S t save load G D d y R L B b M N k f ρ H C X Y W z i u x rows hd hb test a)
    (.andI links err)

#print axioms all_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkTerminal
