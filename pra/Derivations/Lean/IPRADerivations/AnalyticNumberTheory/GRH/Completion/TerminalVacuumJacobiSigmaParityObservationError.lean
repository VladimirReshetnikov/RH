import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityObservations

/-! Summed clock error on the entire square of native block observations. The numerator depends only on the cutoff and the addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 205000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityObservationError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFubini (rowBody row_entry)
open TerminalVacuumJacobiSigmaParityNativeProgram (plane plane_at payload subst_payload)
open TerminalVacuumJacobiSigmaParityCommon (original errorCost cell_error)
open TerminalVacuumJacobiSigmaParityRank (count subst_count)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRiemannRefinement (termsDistance)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiSnapshotWindow (subst_numerator subst_denominator)
open TerminalVacuumJacobiSigmaParityBlock (blockF)
open TerminalVacuumJacobiSigmaParityEnvelope (envelope subst_envelope)
open TerminalVacuumJacobiSigmaParityProgram (parameters subst_parameters)
open TerminalVacuumJacobiSigmaParityTranspose (rawBody rawRows rows_at rawSum)
open TerminalVacuumJacobiSigmaParityObservations (observations observedRows observed subst_observed entry_error line_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def allowance (N d L : PTm n) (a b r s : ZT n) :=
  count L*(count L*envelope N d L a b r s)
ipra_subst allowance [subst_count,subst_envelope]

theorem row_error (N d p q k j L H t : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor j) p)
    (hq : Γ ⊢[PRAAx] le j q) (hk : Γ ⊢[PRAAx] le j k)
    (ht : Γ ⊢[PRAAx] lt t (count L)) :
    Γ ⊢[PRAAx] distanceBounded
      (inst2 observedRows t (pairT (count L) (pairT j (payload N d L a b r s))))
      (inst2 rawRows t (pairT (count L) (parameters p q N (numerator d k) (denominator k) L H a b r s)))
      (count L*envelope N d L a b r s) (unit j) := by
  refine distance_congr (line_at _ _ _).eqSymm (rows_at _ _ _).eqSymm (.eqRefl _) (.eqRefl _) ?_
  apply GaussianRationalRiemannRefinement.sum_distance _ _ _ _ _ _ _ (unit_positive j)
  unfold termsDistance
  ipra_enter [hu] with [hN,hd,hp,hq,hk,ht] using
    [subst_count,subst_parameters,subst_payload,subst_numerator,subst_denominator,subst_envelope,
      subst_phasePrecisionFloor,subst_unit]
  ipra_scope u sh Δ
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  exact entry_error (sh N) (sh d) (sh p) (sh q) (sh k) (sh j) (sh L) (sh H) (sh t) u
    (w a) (w b) (w r) (w s) hN hd hp hq hk ht hu

theorem square_error (N d p q k j L H : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor j) p)
    (hq : Γ ⊢[PRAAx] le j q) (hk : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] distanceBounded
      (observed N d L j a b r s)
      (rawSum L (parameters p q N (numerator d k) (denominator k) L H a b r s))
      (allowance N d L a b r s) (unit j) := by
  unfold allowance observed rawSum
  apply GaussianRationalRiemannRefinement.sum_distance _ _ _ _ _ _ _ (unit_positive j)
  unfold termsDistance
  ipra_enter [ht] with [hN,hd,hp,hq,hk] using
    [subst_count,subst_parameters,subst_payload,subst_numerator,subst_denominator,subst_envelope,
      subst_phasePrecisionFloor,subst_unit]
  ipra_scope t sh Δ
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  exact row_error (sh N) (sh d) (sh p) (sh q) (sh k) (sh j) (sh L) (sh H) t
    (w a) (w b) (w r) (w s) hN hd hp hq hk ht

#print axioms row_error
#print axioms square_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityObservationError
