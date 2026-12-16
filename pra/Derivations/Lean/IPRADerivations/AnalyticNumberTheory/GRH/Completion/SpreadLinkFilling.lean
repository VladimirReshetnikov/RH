import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkRange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkTerminal

/-! Apply the joint size conditions to labelled terminal assignments. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFilling

open_ipra
open SpreadLinkReduction (Tables)
open SpreadLinkLabels (labels)
open SpreadLinkRatio (combined estimates level)
open SpreadLinkTerminal (inputs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem terminal (t : Tables) (save load : PTm 2)
    (G d L b q r N k f ρ H C X Y W A B P Q J F z i u x : PTm n)
    (h : Γ ⊢[PRAAx] range b q r N k f ρ)
    (card : Γ ⊢[PRAAx] sizes G d L k N f H C X Y W)
    (mass : Γ ⊢[PRAAx] estimates b k f ρ X Y A B P Q J F)
    (low : Γ ⊢[PRAAx] level b (q*r) N f ρ (combined A P ρ f) (combined B Q ρ f))
    (rank : Γ ⊢[PRAAx] le (inst2 t.rank i z) f)
    (lab : Γ ⊢[PRAAx] labels save load t.fixer t.scalar
      (pw (q*r) f*bessel q r k f ρ H) G (pairT i z) u x) :
    Γ ⊢[PRAAx] inputs t save load G d L (bessel q r k f ρ H) b (q*r) N k f ρ H C X Y W z i u x := by
  have e := (guards _ _ _ _ _ _ _ h).andE₂
  have v := scale _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h card mass low
  exact .andI e.andE₁ (.andI h.andE₂.andE₂.andE₂.andE₁ (.andI rank (.andI e.andE₂.andE₁
    (.andI e.andE₂.andE₂.andE₁ (.andI v lab)))))

#print axioms terminal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFilling
