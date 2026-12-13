import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairCandidates

/-! One observation mesh pays for the coefficient tests and residual
bounds of every proposed image of the generator. The extra term
pays for the residual of the original observation itself. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (bound_congr)
open TerminalEulerQuotient (original)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def probe (F C m T : PTm n) := calibration F C m + succ (factorSize F C m)*T

private def probeBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  probe (fstT a) (entry (sndT a) (var 0)) (fstT b) (sndT b)

def survey (F L m T : PTm n) := T + ap2 (sumF probeBody) m (pairT (pairT F L) (pairT m T))

ipra_subst probe [subst_factorSize,subst_calibration]
ipra_subst survey

theorem survey_at (F L m T j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] le (probe F (entry L j) m T) (survey F L m T) := by
  have e : Γ ⊢[PRAAx] inst2 probeBody j (pairT (pairT F L) (pairT m T)) ≐
      probe F (entry L j) m T := by ipra_eval [probeBody,subst_probe]
  exact le_trans (le_congr e (.eqRefl _) (term_le_sum probeBody hj)) (le_add_left _ _)

theorem candidate_residual (F L m T u i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (h : Γ ⊢[PRAAx] endomorphisms F L m) (ht : Γ ⊢[PRAAx] le one T)
    (hu : Γ ⊢[PRAAx] le (survey F L m T) u) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] bounded (evaluate (original F m) (entry (candidates L m (root F m u i)) j)) one T := by
  have d := Common.one_le_mul _ _ (Common.one_le_succ (factorSize F (entry L j) m)) ht
  have a := root_bounds _ _ _ _ _ hi rank d (le_trans (le_add_left _ _)
    (le_trans (survey_at _ _ _ _ _ hj) hu))
  exact bound_congr (evaluate_congr (.eqRefl _) (candidate _ _ _ _ hj).eqSymm) (.eqRefl _) (.eqRefl _)
    (transformed F _ m _ T (le_trans (Common.one_le_succ _) hi) (at_index _ _ _ _ h hj) ht a.andE₁ a.andE₂)

#print axioms survey_at
#print axioms candidate_residual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
