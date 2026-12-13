import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriodTurns

/-! Compare signed turns by cross multiplication before passing
to native phase names. The comparison also works at zeros of the
section. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeriodAngle

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder subst_remainder)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseArithmetic (rootSample_scale_order)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianNameConjugation (equal_samples_cross pointwiseEqual)
open GaussianNameEquivalence (crossEquivalent)
open TerminalVacuumJacobiCoordinateScale (scaled signed_scale euclidean_scale)
open TerminalVacuumJacobiNamedPhaseAdd (name data subst_data)
open TerminalVacuumJacobiPhaseName (nameF name_at snapshot)
open TerminalVacuumJacobiSigmaCoordinates (sigmaIndex)
open TerminalVacuumJacobiSigmaTwistedPeriod (phase)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)
open TerminalVacuumPeriodPhase (pairing)
open TerminalVacuumSignedPhaseMod (phase_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem refine_turn (p P K : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] rootSample p (K*P) (remainder (scaled K a) (K*P)) ≐ rootSample p P (remainder a P) := by
  refine .eqTrans ?_ (rootSample_scale_order p P (remainder a P) K hp hk)
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,.eqRefl (K*P),(euclidean_scale K P a hk hp).andE₂] using [subst_rootSample]

private theorem turn_at (p P Q : PTm n) (a b : ZT n)
    (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le one Q)
    (eq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat Q*a) (ZT.ofNat P*b)) :
    Γ ⊢[PRAAx] rootSample p P (remainder a P) ≐ rootSample p Q (remainder b Q) := by
  have same : Γ ⊢[PRAAx] ZT.eq (scaled Q a-scaled P b) (ZT.ofNat (Q*P)*ZT.ofNat zero) := by
    ipra_lc ZT.toZ_eq (signed_scale (Γ := Γ) Q a)+ZT.toZ_eq eq-ZT.toZ_eq (signed_scale (Γ := Γ) P b)
  have bridge := phase_congr p _ _ _ _ (Common.one_le_mul _ _ hq hp) same
  refine (refine_turn p P Q a hp hq).eqSymm.eqTrans (bridge.eqTrans ?_)
  refine .eqTrans ?_ (refine_turn p Q P b hq hp)
  unfold scaled
  ipra_congr (rootSample (var 0) (var 1) (remainder ⟨var 2,var 3⟩ (var 1)) : PTm 4)
    with [.eqRefl p,mul_comm Q P,.eqRefl (P*b.pos),.eqRefl (P*b.neg)] using [subst_rootSample,subst_remainder,ZT.subst]

theorem turn_equiv (P Q : PTm n) (a b : ZT n)
    (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le one Q)
    (eq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat Q*a) (ZT.ofNat P*b)) :
    Γ ⊢[PRAAx] crossEquivalent nameF nameF (data P a) (data Q b) := by
  apply equal_samples_cross _ _ _ _ (name _ _ hp) (name _ _ hq)
  unfold pointwiseEqual
  ipra_enter with [hp,hq,eq] using [subst_data,ZT.subst_eq,ZT.subst_mul,ZT.subst_ofNat]
  ipra_scope j sh Δ
  exact (name_at _ _ j).eqTrans ((turn_at (phasePrecisionFloor (snapshot j)) _ _ _ _ hp hq eq).eqTrans
    (name_at _ _ j).eqSymm)

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

theorem phase_equiv (N M : PTm n) (a b r s u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M)
    (ea : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat M*a) (ZT.ofNat N*r))
    (eb : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat M*b) (ZT.ofNat N*s)) :
    Γ ⊢[PRAAx] crossEquivalent nameF nameF (phase N a b u v) (phase M r s u v) := by
  apply turn_equiv _ _ _ _ (order_positive _ hN) (order_positive _ hM)
  ipra_lc [phaseOrder,sigmaIndex,pairing] -(128*𝔞 N*𝔞 M*ZT.toZ Γ v)*ZT.toZ_eq ea+
    (128*𝔞 N*𝔞 M*ZT.toZ Γ u)*ZT.toZ_eq eb

#print axioms turn_equiv
#print axioms phase_equiv

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeriodAngle
