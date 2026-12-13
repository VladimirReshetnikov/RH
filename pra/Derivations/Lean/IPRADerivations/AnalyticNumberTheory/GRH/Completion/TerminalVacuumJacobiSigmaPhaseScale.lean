import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSimpleZero

/-! The signed phase of the undamped gauge respects refinement
of the CM coordinates. The phase index and the order acquire the
same square factor. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPhaseScale

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder subst_remainder)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseArithmetic (rootSample_scale_order)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianNameConjugation (equal_samples_cross pointwiseEqual)
open GaussianNameEquivalence (crossEquivalent)
open TerminalVacuumJacobiCoordinateScale (scaled signed_scale euclidean_scale)
open TerminalVacuumJacobiGaugeCoordinates (phaseCorrection subst_phaseCorrection)
open TerminalVacuumJacobiNamedPhaseAdd (name data subst_data)
open TerminalVacuumJacobiPhaseName (nameF name_at snapshot)
open TerminalVacuumJacobiSummand (phaseOrder order_positive subst_phaseOrder)
open TerminalVacuumSignedPhaseMod (phase_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem phase_at (p m B : PTm n) (a b : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hB : Γ ⊢[PRAAx] le one B) :
    let P := phaseOrder (two*(m*B))
    let O := phaseOrder (two*B)
    Γ ⊢[PRAAx] rootSample p P (remainder (-phaseCorrection (scaled m a) (scaled m b)) P) ≐
      rootSample p O (remainder (-phaseCorrection a b) O) := by
  intro P O
  let z := -phaseCorrection a b
  let z' := -phaseCorrection (scaled m a) (scaled m b)
  let F := m*m
  have hF := Common.one_le_mul _ _ hm hm
  have hO := order_positive (two*B) (Common.one_le_mul _ _ Common.one_le_two hB)
  have hP := order_positive (two*(m*B)) (Common.one_le_mul _ _ Common.one_le_two (Common.one_le_mul _ _ hm hB))
  have ep : Γ ⊢[PRAAx] P ≐ F*O := by unfold P O F phaseOrder; ipra_ring
  have ez : Γ ⊢[PRAAx] ZT.eq (z'-scaled F z) (ZT.ofNat P*ZT.ofNat zero) := by
    have e : Γ ⊢[PRAAx] ZT.eq z' (scaled F z) := by
      apply ZT.derive
      rw [ZT.toZ_eq (signed_scale (Γ := Γ) F z)]
      simp only [z',z,F,phaseCorrection,ZT.toZ_neg,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,
        ZT.toZ_eq (signed_scale (Γ := Γ) m a),ZT.toZ_eq (signed_scale (Γ := Γ) m b)]
      ipra_simps
      ring
    ipra_lc ZT.toZ_eq e
  have agree := phase_congr p P z' (scaled F z) (ZT.ofNat zero) hP ez
  have remScale : Γ ⊢[PRAAx] remainder (scaled F z) P ≐ F*remainder z O := by
    have read : Γ ⊢[PRAAx] remainder (scaled F z) P ≐ remainder (scaled F z) (F*O) := by
      unfold scaled
      ipra_congr (remainder ⟨var 0,var 1⟩ (var 2) : PTm 3) with [.eqRefl _,.eqRefl _,ep]
        using [subst_remainder,ZT.subst]
    exact read.eqTrans (euclidean_scale F O z hF hO).andE₂
  have read : Γ ⊢[PRAAx] rootSample p P (remainder (scaled F z) P) ≐ rootSample p (F*O) (F*remainder z O) := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p,ep,remScale] using [subst_rootSample]
  exact agree.eqTrans (read.eqTrans (rootSample_scale_order p O (remainder z O) F hO hF))

open private subst_scaled from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWindowScale

theorem phase_scale (m B : PTm n) (a b : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] crossEquivalent nameF nameF
      (data (phaseOrder (two*(m*B))) (-phaseCorrection (scaled m a) (scaled m b)))
      (data (phaseOrder (two*B)) (-phaseCorrection a b)) := by
  have hp := order_positive (two*(m*B)) (Common.one_le_mul _ _ Common.one_le_two (Common.one_le_mul _ _ hm hB))
  have ho := order_positive (two*B) (Common.one_le_mul _ _ Common.one_le_two hB)
  apply equal_samples_cross _ _ _ _ (name _ _ hp) (name _ _ ho)
  unfold pointwiseEqual
  ipra_enter with [hm,hB] using [subst_data,subst_phaseOrder,subst_phaseCorrection,subst_scaled,ZT.subst_neg]
  ipra_scope j sh Δ
  let w := fun (x : ZT n) => x.subst (fun i => var i.succ)
  exact (name_at _ _ j).eqTrans ((phase_at (phasePrecisionFloor (snapshot j)) (sh m) (sh B)
    (w a) (w b) hm hB).eqTrans (name_at _ _ j).eqSymm)

#print axioms phase_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPhaseScale
