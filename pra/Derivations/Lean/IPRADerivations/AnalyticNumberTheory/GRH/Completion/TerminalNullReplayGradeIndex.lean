import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullOuterGrade

/-! Specialize the simultaneous grade estimate to a pair of individual
replayed directions and a chosen basis coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Both ends use the same flag X. The pairing itself is independent
of the flag and retains the original direction indices. -/
theorem flag_grade (p F S H m J N U M K A B E r Q e w D I X : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hI : Γ ⊢[PRAAx] le I D)
    (perm : Γ ⊢[PRAAx] routes A B Q r) (lim : Γ ⊢[PRAAx] boundedEdges E J r)
    (he : Γ ⊢[PRAAx] lt e r) (hw : Γ ⊢[PRAAx] indicesAdmissible Q N F w) :
    Γ ⊢[PRAAx] gradedEquations p (pw p J) D I
      (pairingGrade p F S m J N U M K A B E r (dirSite w) e (dirHeight w) (dirIndex w)
        (partnerHeight w) (partnerIndex w) X D I)
      (indexedPairing p F S H m J N U M K A B E r e w) := by
  let s := dirSite w
  let t := entry (entry A e) s
  let h := dirHeight w
  let i := dirIndex w
  let g := partnerHeight w
  let j := partnerIndex w
  let q := pw p (entry E e)
  have hh := hw.andE₂.andE₁
  have hi := hw.andE₂.andE₂.andE₁
  have hg := hw.andE₂.andE₂.andE₂.andE₁
  have hj := hw.andE₂.andE₂.andE₂.andE₂.andE₁
  have hl := hw.andE₂.andE₂.andE₂.andE₂.andE₂
  have price := (height_point_grade p F S m J N U M K A B E r s t h i g j
    X D I q hh hi).eqSymm
  have value := replay_pairing_input p F S H m J N U M K A B E r s e h i g j
    (dirCoordinate w) hp hh hi hg hl
  unfold pairingGrade indexedPairing
  ipra_rw [price,value] using [subst_gradedEquations]
  exact outer_table_grade p F S H m J N U M K A B E r Q s e (succ g) (heightPoint N h i q)
    j X D I (dirCoordinate w) hp hF hI perm lim hw.andE₁ he hg
    (height_point_degree N h i q hh hi) hj hl

theorem indexed_grade (p F S H m J N U M K A B E r Q e w D I : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hI : Γ ⊢[PRAAx] le I D)
    (perm : Γ ⊢[PRAAx] routes A B Q r) (lim : Γ ⊢[PRAAx] boundedEdges E J r)
    (he : Γ ⊢[PRAAx] lt e r) (hw : Γ ⊢[PRAAx] indicesAdmissible Q N F w) :
    Γ ⊢[PRAAx] gradedEquations p (pw p J) D I
      (indexedGrade p F S m J N U M K A B E r e w D I)
      (indexedPairing p F S H m J N U M K A B E r e w) :=
  flag_grade p F S H m J N U M K A B E r Q e w D I (dirRow w) hp hF hI perm lim he hw

#print axioms flag_grade
#print axioms indexed_grade

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
