import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSimpleZero

/-! Negating a signed angle gives an explicit inverse for
the corresponding Gaussian phase. At a full turn the observation
is exactly one at every sample. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPhaseInverse

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder)
open ChangedLevelPrimeIdentity (root_at_zero)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianNameArithmetic (multiplyF)
open GaussianNameConjugation (equal_samples_cross pointwiseEqual)
open GaussianNameEquivalence (crossEquivalent cross_trans)
open GaussianNameRingLaws (oneF one_fast one_at)
open GaussianRationalReciprocal (qone)
open TerminalVacuumJacobiNamedPhaseAdd (name data mulData subst_data multiplication)
open TerminalVacuumJacobiPhaseName (nameF name_at snapshot)
open TerminalVacuumSignedPhaseAdd (remainder_nat)
open TerminalVacuumSignedPhaseMod (phase_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem paired_at (p P : PTm n) (a : ZT n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] rootSample p P (remainder (a + -a) P) ≐ qone := by
  let z : ZT n := ZT.ofNat zero
  have angle : Γ ⊢[PRAAx] ZT.eq (a + -a - z) (ZT.ofNat P*z) := by ipra_lc [z]
  have r := (remainder_nat P zero hP).eqTrans (rem_zero P)
  have read : Γ ⊢[PRAAx] rootSample p P (remainder z P) ≐ rootSample p P zero := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p,.eqRefl P,r] using [subst_rootSample]
  exact (phase_congr p P (a + -a) z z hP angle).eqTrans (read.eqTrans (root_at_zero p P hP))

theorem inverse (P z : PTm n) (a : ZT n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF nameF nameF) oneF (mulData P a (-a)) z := by
  refine cross_trans _ _ _ _ _ _ (multiplication P a (-a) hP) ?_
  apply equal_samples_cross _ _ _ _ (name _ _ hP) (one_fast z)
  unfold pointwiseEqual
  ipra_enter with [hP] using [subst_data,ZT.subst_add,ZT.subst_neg]
  ipra_scope j sh Δ
  let w := a.subst (fun i => var i.succ)
  exact (name_at _ _ j).eqTrans ((paired_at (phasePrecisionFloor (snapshot j)) (sh P) w hP).eqTrans
    (one_at j (sh z)).eqSymm)

#print axioms inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPhaseInverse
