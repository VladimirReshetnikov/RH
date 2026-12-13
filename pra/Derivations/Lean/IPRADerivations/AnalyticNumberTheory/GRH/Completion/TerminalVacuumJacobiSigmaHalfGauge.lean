import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaTwistedScale

/-! At zero height and the origin the gauge is one on every
mesh. This identifies each origin value with its holomorphic chart. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfGauge

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameConjugation (equal_samples_cross pointwiseEqual)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNameRingLaws (oneF one_at one_fast)
open TerminalVacuumJacobiChartOverlap (gF gData jF jData cF cData)
open TerminalVacuumJacobiGaugeCoordinates (phaseCorrection)
open TerminalVacuumJacobiGaugeIdentification (productF productData named_equivalence)
open TerminalVacuumJacobiNamedPhaseAdd (data multiplication modulus)
open TerminalVacuumJacobiPhaseName (nameF)
open TerminalVacuumJacobiSigmaZeroGauge (gauge_phase)
open TerminalVacuumJacobiSummand (order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

theorem phase_one (P z : PTm n) (a : ZT n)
    (hP : Γ ⊢[PRAAx] le one P) (ea : Γ ⊢[PRAAx] ZT.eq a o) :
    Γ ⊢[PRAAx] crossEquivalent nameF oneF (data P a) z := by
  have step := modulus P a (o + -o) o hP (by ipra_lc ZT.toZ_eq ea)
  have pair := cross_symm _ _ _ _ (multiplication P o (-o) hP)
  exact cross_trans _ _ _ _ _ _ step (cross_trans _ _ _ _ _ _ pair
    (TerminalVacuumJacobiSigmaPhaseInverse.inverse P z o hP))

theorem chart_eq (N d : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent jF cF (jData N d o o) (cData N d zero o o) := by
  have gauge := cross_trans _ _ _ _ _ _ (gauge_phase N d zero o o hN hd (.eqRefl _))
    (phase_one _ zero _ (order_positive N hN) (by ipra_lc [phaseCorrection]))
  refine cross_trans _ _ _ _ _ _ ?_ (named_equivalence N d zero o o hN hd)
  ipra_name_ring with [gauge,TerminalVacuumJacobiPointName.point_name N d o o hN hd]
    using [gF,gData,jF,jData,productF,productData]

theorem origin_one (d z : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent jF oneF (jData one d o o) z := by
  apply equal_samples_cross _ _ _ _ (TerminalVacuumJacobiPointName.point_name one d o o (le_refl _) hd) (one_fast z)
  unfold pointwiseEqual
  ipra_enter with [hd] using [jData,TerminalVacuumJacobiPointName.subst_data,ZT.subst_ofNat,one]
  ipra_scope j sh Δ
  exact (TerminalVacuumJacobiPointName.name_at_origin j (sh d) hd).eqTrans (one_at j (sh z)).eqSymm

#print axioms phase_one
#print axioms chart_eq
#print axioms origin_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfGauge
