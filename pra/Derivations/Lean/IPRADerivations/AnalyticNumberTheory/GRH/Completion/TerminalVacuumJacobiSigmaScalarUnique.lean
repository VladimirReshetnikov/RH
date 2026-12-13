import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaScalarPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaUnweightedModulus

/-! The derivative normalization is independent of the positive
auxiliary height. The same scalar therefore normalizes sigma at
every point, even outside the overlap of the two charts. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaScalarUnique

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameBounds (subst_U)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (equivalent_of_envelope)
open GaussianValueNormalizerExtensionality (rawDiagonal)
open TerminalVacuumJacobiSigmaChartModulus (subst_scalar)
open TerminalVacuumJacobiSigmaName (candidate_name)
open TerminalVacuumJacobiSigmaNormalize (scalarF scalar sigmaF sigma)
open TerminalVacuumJacobiSigmaScalarComparison (cost budget scalar_name)
open TerminalVacuumJacobiSigmaScalarPair (compare_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst cost
ipra_subst budget

theorem scalar_unique (d H L : PTm n)
    (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] crossEquivalent scalarF scalarF (scalar d H) (scalar d L) := by
  refine equivalent_of_envelope _ _ _ _ (budget d H L) (scalar_name _ _ hd) (scalar_name _ _ hd) ?_
  unfold rawDiagonal
  ipra_enter with [hd,hH,hL] using [subst_scalar,subst_budget]
  ipra_scope t sh Δ
  exact compare_at (sh d) (sh H) (sh L) t hd hH hL

theorem sigma_unique (m d H L : PTm n) (u v : ZT n) (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] crossEquivalent sigmaF sigmaF (sigma m d H u v) (sigma m d L u v) := by
  ipra_name_ring with [scalar_unique d H L hd hH hL,scalar_name d H hd,scalar_name d L hd,
    candidate_name m d u v hm hd] using [sigmaF,sigma]

#print axioms scalar_unique
#print axioms sigma_unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaScalarUnique
