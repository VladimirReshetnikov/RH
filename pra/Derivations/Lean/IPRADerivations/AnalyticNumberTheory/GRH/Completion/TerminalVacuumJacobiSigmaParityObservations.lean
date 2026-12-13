import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityEnvelope

/-! The Gaussian matrix of native block observations and a uniform comparison of each entry against the transposed parity sum. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityObservations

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def observations : PTm 2 :=
  let z := sndT (var 1)
  ap2 blockF (fstT z) (inst2 (rowBody (plane false)) (var 0) (pairT (fstT (var 1)) (sndT z)))

def observedRows : PTm 2 :=
  sum observations (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

def observed (N d L j : PTm n) (a b r s : ZT n) :=
  sum observedRows (count L) (pairT (count L) (pairT j (payload N d L a b r s)))
ipra_subst observed [subst_count,subst_payload,subst_sum]

theorem observed_at (N d L t u j : PTm n) (a b r s : ZT n) :
    Γ ⊢[PRAAx] inst2 observations u (pairT t (pairT j (payload N d L a b r s))) ≐
      ap2 blockF j (original N d a b r s ⟨t,L⟩ ⟨u,L⟩) := by
  change Γ ⊢[PRAAx] Syn.subst ![u,pairT t (pairT j (payload N d L a b r s))] observations ≐ _
  simp only [observations,subst_ap2,subst_inst2,subst_pairT,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  refine congrAp2 _ (by ipra_pair_simp) ?_
  refine Prf.eqTrans ?_ ((row_entry (plane false) t u _).eqTrans (plane_at false N d L t u a b r s))
  exact TerminalVacuumJacobiSigmaParityInterleave.inst_congr _ (.eqRefl _) (by ipra_pair_simp)

theorem line_at (D t x : PTm n) : Γ ⊢[PRAAx]
    inst2 observedRows t (pairT D x) ≐ sum observations D (pairT t x) := by
  simp only [inst2,observedRows,subst_sum,subst_fstT,subst_pairT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact GaussianRationalFiniteSum.sum_index_congr _ (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))

theorem entry_error (N d p q k j L H t u : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor j) p)
    (hq : Γ ⊢[PRAAx] le j q) (hk : Γ ⊢[PRAAx] le j k)
    (ht : Γ ⊢[PRAAx] lt t (count L)) (hu : Γ ⊢[PRAAx] lt u (count L)) :
    Γ ⊢[PRAAx] distanceBounded
      (inst2 observations u (pairT t (pairT j (payload N d L a b r s))))
      (inst2 rawBody u (pairT t (parameters p q N (numerator d k) (denominator k) L H a b r s)))
      (envelope N d L a b r s) (unit j) :=
  distance_congr (observed_at _ _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono_same (unit_positive _)
      (TerminalVacuumJacobiSigmaParityEnvelope.bound N d L t u a b r s ht hu)
      (cell_error _ _ _ _ _ _ _ _ _ _ _ _ _ _ hN hd hp hq hk))

#print axioms observed_at
#print axioms line_at
#print axioms entry_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityObservations
