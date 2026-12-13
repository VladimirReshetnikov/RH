import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaFactorScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaTwistedScale

/-! The normalized unweighted sigma value depends only on the
rational mesh point. The auxiliary height can be changed while
refining the grid, and each original factor keeps its own clock. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaMeshScale

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiply_equivalent)
open GaussianNameEquivalence (crossEquivalent cross_to_diagonal)
open GaussianNameReciprocal (name_fast names_equivalent)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiCoordinateScale (scaled)
open TerminalVacuumJacobiHermitianSection (factor_name factor_apart inverseF)
open TerminalVacuumJacobiSigmaFactorScale (factor_scale)
open TerminalVacuumJacobiSigmaName (twisted_name twistedF candidateF candidateData candidate_name)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma scalarF)
open TerminalVacuumJacobiSigmaScalarComparison (scalar_name)
open TerminalVacuumJacobiSigmaScalarUnique (scalar_unique)
open TerminalVacuumJacobiSigmaTwistedScale (twisted_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem candidate_scale (m B d : PTm n) (a b : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent candidateF candidateF
      (candidateData (m*B) d (scaled m a) (scaled m b)) (candidateData B d a b) := by
  have hM := Common.one_le_mul _ _ hm hB
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have hD := Common.one_le_mul _ _ Common.one_le_two hM
  have hf := factor_name (two*(m*B)) d (scaled m a) (scaled m b) hD hd
  have hg := factor_name (two*B) d a b hN hd
  have ha := factor_apart (two*(m*B)) d (scaled m a) (scaled m b) hD hd
  have hb := factor_apart (two*B) d a b hN hd
  have inv := names_equivalent tF tF _ _ _ _ hf hg ha hb
    (cross_to_diagonal _ _ _ _ (factor_scale m B d a b hm hB hd))
  exact multiply_equivalent inverseF inverseF twistedF twistedF _ _ _ _
    (name_fast tF _ _ hf ha) (name_fast tF _ _ hg hb)
    (twisted_name (m*B) d (scaled m a) (scaled m b) hM hd) (twisted_name B d a b hB hd)
    (cross_to_diagonal _ _ _ _ inv) (cross_to_diagonal _ _ _ _ (twisted_scale m B d a b hm hB hd))

theorem sigma_scale (m B d H L : PTm n) (a b : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hH : Γ ⊢[PRAAx] le one H) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] crossEquivalent sigmaF sigmaF
      (sigma (m*B) d H (scaled m a) (scaled m b)) (sigma B d L a b) := by
  have hM := Common.one_le_mul _ _ hm hB
  exact multiply_equivalent scalarF scalarF candidateF candidateF _ _ _ _
    (scalar_name d H hd) (scalar_name d L hd)
    (candidate_name (m*B) d (scaled m a) (scaled m b) hM hd) (candidate_name B d a b hB hd)
    (cross_to_diagonal _ _ _ _ (scalar_unique d H L hd hH hL))
    (cross_to_diagonal _ _ _ _ (candidate_scale m B d a b hm hB hd))

#print axioms candidate_scale
#print axioms sigma_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaMeshScale
