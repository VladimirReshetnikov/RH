import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicSampling

/-! To recover m coefficients the mixed sums only need the
original 2m readings. The zero delay lets us keep the final
index below 2m, including in degree one. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open RationalGaussianEmbedding (embed embed_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul)
open TerminalLatticeCyclic (moments scale packet subst_moments subst_scale subst_packet)
open TerminalTraceRecovery (vector subst_vector signed)
open TerminalLatticeChart (tracks subst_tracks delayed_perturb)
open TerminalLatticeMixed (analytic arithmetic height height_bound subst_height moment exactMoment)
open GaussianPolynomialMultiplicationMatrix (slot_range slot_complement)
open TerminalGeneratorReadback (value)
open TerminalInverseColumn (read read_at subst_read)
open TerminalCrossScalar (row_at)
open GaussianRationalMonicReduction (singleton_lookup)
open RationalPolynomialGaussianEmbedding (coefficients coefficient_lookup coefficientBody)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem short_comparison (B T Z m D i : PTm n)
    (hb : Γ ⊢[PRAAx] length B ≐ m) (hi : Γ ⊢[PRAAx] lt i m) (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] tracks B T m (pred (m+m)) D) :
    Γ ⊢[PRAAx] distanceBounded (moment B Z m i) (embed (exactMoment T Z m i)) (m*height Z m) D := by
  have a : Γ ⊢[PRAAx] le one (m+m) := le_trans (le_trans (Common.one_le_succ _) hi) (le_add_right _ _)
  have k : Γ ⊢[PRAAx] le (i+(zero+m)) (pred (m+m)) := by
    ipra_le sl hi with natEq (Common.pos_of_one_le a)
  exact distance_congr (analytic B Z m i hb hi) (arithmetic T Z m i hi) (.eqRefl _) (.eqRefl _)
    (delayed_perturb _ _ _ _ _ _ _ _ _ hb hi k hd (height_bound Z m) e)

theorem original_entry (H m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (read (vector H m) m) i ≐ entry H i := by
  have a := (entry_congr (row_at (read (vector H m) m) m i hi) (.eqRefl zero)).eqTrans (singleton_lookup _)
  exact a.eqSymm.eqTrans ((read_at _ _ _ hi).eqTrans ((TerminalTraceRecovery.at_vector _ _ _ (slot_range _ _ hi)).eqTrans
    (entry_congr (.eqRefl H) (slot_complement m i hi))))

theorem original_rows (H m : PTm n) :
    Γ ⊢[PRAAx] coefficients (read (vector H m) m) m ≐ coefficients H m := by
  apply sequence_congr_bounded
  ipra_enter [hi] using [subst_read,subst_vector]
  refine (sequence_decode coefficientBody hi).eqSymm.eqTrans ((coefficient_lookup _ _ _ hi).eqTrans ?_)
  exact (embed_congr (original_entry _ _ _ hi)).eqTrans
    ((coefficient_lookup _ _ _ hi).eqSymm.eqTrans (sequence_decode coefficientBody hi))

theorem original_value (H m z : PTm n) :
    Γ ⊢[PRAAx] value (read (vector H m) m) m z ≐ value H m z := by
  unfold value RationalConstantEvaluation.value
  ipra_rw [original_rows H m]

#print axioms short_comparison
#print axioms original_entry
#print axioms original_rows
#print axioms original_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
