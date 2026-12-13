import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairLocate

/-! Find a conjugating endomorphism without identifying its index in
advance. The input consists of a list of endomorphisms whose
values are separated at one common finite observation. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalSeparatedDeflation (separation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def resolution (F m Q : PTm n) := succ (two*Q) + (threshold F m + threshold F m)
def stage (F L m Q : PTm n) := survey F L m (depth F L m (resolution F m Q))
def choose (F L m Q i : PTm n) :=
  entry L (slot F L m (resolution F m Q) (stage F L m Q) i)

def split (F L m Q i : PTm n) :=
  length L ≐ m ⋏ endomorphisms F L m ⋏ le one Q ⋏
    separation (images F L m (stage F L m Q) i) Q

ipra_subst resolution [subst_threshold]
ipra_subst stage [subst_survey,subst_depth,subst_resolution]
ipra_subst choose [subst_slot,subst_stage,subst_resolution]
ipra_subst split [subst_endomorphisms,GaussianRationalSeparatedDeflation.subst_separation,subst_images,subst_stage]

theorem selected (F L m Q i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (h : Γ ⊢[PRAAx] split F L m Q i) :
    Γ ⊢[PRAAx] witness F (choose F L m Q i) m i (stage F L m Q) := by
  let R := resolution F m Q
  let T := depth F L m R
  let u := stage F L m Q
  have late : Γ ⊢[PRAAx] lt (two*Q) R := le_add_right _ _
  have hr := le_trans (Common.one_le_succ _) late
  have hd : Γ ⊢[PRAAx] le one (threshold F m) := le_trans (Common.one_le_succ _) (le_add_left _ _)
  have v := locate F L m Q R u i hi rank h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁ late
    (le_refl _) h.andE₂.andE₂.andE₂
  have a := survey_at F L m T _ v.andE₁
  refine .andI (at_index _ _ _ _ h.andE₂.andE₁ v.andE₁)
    (.andI (le_trans (le_add_right _ _) a) ?_)
  exact distance_radius_mono _ _ _ _ _ _ hr hd
    (by unfold R resolution; ipra_le sl (zero_le (succ (two*Q)))) v.andE₂

#print axioms selected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
