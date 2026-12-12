import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProbeTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProbeCost
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProbeSignal

/-! Replace matrix-valued covariance by a signal on the group.
The required comparison can use the mean of these scalars over
the nonzero dilations. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr)
open GaussianRationalHorner (qmul qadd canonical subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalConjugation (point subst_point point_congr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianPositiveRealArithmetic (positive positive_add positive_multiply positive_congr
  positive_natural subst_positive)
open SpreadProjectionPairing (orthogonal)
open SpreadMatrixCompression renaming energy → massSq, subst_energy → subst_massSq
open SpreadMatrixTrace (same subst_same read chain pre post flip tr subst_tr trace_eq)
open SpreadOrthogonalProjector (adjoint subst_adjoint gram subst_gram)
open SpreadClassPairing (combination subst_combination character character_at coeff symmetrize)
open SpreadGramError (inner subst_inner)
open SpreadLevelScale (coefficient share)
open SpreadClassMass (price)
open SpreadPairingPositive (energy_real)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def observations (A E : PTm 2) := signal (character A) (character (probe E))

def observedAt (J d a V F N l u : PTm n) :=
  signalData J d (pairT d a) (pairT l (probeData V F N l u))

ipra_subst observedAt

theorem observation_energy (A E : PTm 2) (G d b P a M X V F N l u J L r : PTm n)
    (hj : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one d) (hl : Γ ⊢[PRAAx] le one L)
    (ha : Γ ⊢[PRAAx] compressed A G P b d a M X) :
    let K := coefficient b
    let B := J*d
    let Q := combination firstRow E G N P u
    let z := observedAt J d a V F N l u
    (Γ ⊢[PRAAx] orthogonal Q N) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint (L*B)) (massSq V N l))) →
    (Γ ⊢[PRAAx] price B (L*K*K) (massSq F N l)) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint (B*num 64)) (symmetrize (num 16*B) r))) →
    (Γ ⊢[PRAAx] excess (pairing (observations A E) G K P z) r) →
    (Γ ⊢[PRAAx] share X M d) := by
  intro K B Q z hq hv hf ref hs
  have hz := probe_projected _ _ _ _ _ _ _ _ hl hq hv hf
  refine probe_share _ _ _ _ _ _ _ _ hj ref hs hz ?_ (energy_real _ _ _) (compressed_trace _ _ _ _ _ _ _ _ ha)
  exact (signal_sum (character A) (character (probe E)) J d G K P (pairT d a)
    (pairT l (probeData V F N l u)) (Common.one_le_mul _ _ hj hd)).eqTrans
      (qadd_congr (.eqRefl _) (qmul_congr (.eqRefl _) (probe_trace E V F G N l P u).eqSymm))

#print axioms observation_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
