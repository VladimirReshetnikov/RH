import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakColumns

/-! Closed iPRA coverage for the sigma pair, the two kernel sections and the normalized interpolation columns. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakAtlas

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (decode)
open GaussianNameReciprocal (apart)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma)
open TerminalVacuumJacobiSigmaPeakEither (here there either)
open TerminalVacuumJacobiSigmaPeakSection (cover)
open TerminalVacuumJacobiSigmaPeakColumns (columns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def statement (B d H : PTm n) (a b : ZT n) :=
  (le one B ⋏ le (num 5) d) ⟶
    (apart sigmaF (here B d H a b) (sigma B d H a b) ⋎
      apart sigmaF (there B d H a b) (sigma B d H (a+halfPoint B) b)) ⋏
    TerminalVacuumJacobiSigmaPeakSection.alternatives B d H a b ⋏
    TerminalVacuumJacobiSigmaPeakColumns.alternatives B d H a b

theorem atlas (B d H : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] statement B d H a b := by
  refine .impI ?_
  have h : (le one B ⋏ le (num 5) d) :: Γ ⊢[PRAAx] le one B ⋏ le (num 5) d := Prf.hyp0
  exact .andI (either B d H a b h.andE₁ h.andE₂)
    (.andI (cover B d H a b h.andE₁ h.andE₂) (columns B d H a b h.andE₁ h.andE₂))

theorem atlas_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (statement (var 0) (var 1) (var 2) (decode (var 3)) (decode (var 4))) :=
  closeUniv 5 (atlas _ _ _ _ _)

#print axioms atlas
#print axioms atlas_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakAtlas
