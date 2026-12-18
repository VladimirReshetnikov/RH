import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramSeed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisSourcePivots
import IPRADerivations.Combinatorics.WeightedTests.EmptyFiberMass

/-! # The seed cell with any number of paired copies

At stage zero the empty diagram has a single marking. The only
contribution to the width of each copy comes from the cyclic factors.
Pair the copies to obtain the real width of a Gaussian input. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (empty_fibers)
open TerminalReferenceGram (blank blank_columns seed_dimensions seed_index seed_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def seedWidth (f z B : PTm n) := pw (succ z) f * B

ipra_subst seedWidth

theorem seed_boxes (f : PTm n) :
    Γ ⊢[PRAAx] boxesByColour blank zero f zero :=
  empty_fibers _ _ _ _ _ _ blank_columns

theorem seed_width (f z B : PTm n) :
    Γ ⊢[PRAAx] seedWidth f z B * two ≐ sumWidth blank zero zero (pw (succ z) f * (B*two)) := by
  unfold sumWidth seedWidth
  ipra_rw [(seed_dimensions blank blank_columns).andE₂]
  ipra_ring

theorem seed_positive {B : PTm n} (f z : PTm n) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le one (seedWidth f z B) :=
  Common.one_le_mul _ _ (pw_one_le (Common.one_le_succ _) _) hb

theorem seed_conditions {f : PTm n} (z B : PTm n) (hf : Γ ⊢[PRAAx] le one f) :
    Γ ⊢[PRAAx] sourceConditions blank zero zero one f one zero z (B*two) (seedWidth f z B * two) :=
  .andI (seed_index blank) (.andI (le_congr (.eqRefl _) (seed_length blank).eqSymm (le_refl one))
    (.andI (le_refl one) (.andI hf (.andI (le_refl one) (.andI (zero_le _)
      (.andI (seed_boxes f) (seed_width f z B)))))))

#print axioms seed_boxes
#print axioms seed_width
#print axioms seed_positive
#print axioms seed_conditions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
