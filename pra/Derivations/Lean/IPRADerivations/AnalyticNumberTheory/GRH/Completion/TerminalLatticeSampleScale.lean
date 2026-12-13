import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePrefix

/-! Clear the denominator of the mixed traces before rounding.
One explicit accuracy suffices for every i below the degree. -/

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
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalRepresentations (represents_multiply)
open RationalArithmetic (multiply multiply_guard)
open RationalNormalForm (normalize_well_formed)
open RationalGaussianEmbedding (embed_multiply)
open TerminalLatticeCyclic (scale_positive clear_at)
open GaussianRationalFiberVandermonde (table_length)
open TerminalLatticeJoint (exact_well_formed)
open TerminalLatticeMixed (exactMoment height subst_height scalar subst_scalar moment multiply_error bound)
open TerminalLatticeChart (tracks)
open TerminalTraceClock (observed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def multiplier (D : PTm n) := normalize (ZT.ofNat D) one
def precision (F H m : PTm n) :=
  succ (scalar (multiplier (scale F H m)) * (m*height (vector H m) m) * num 8)
ipra_subst multiplier
ipra_subst precision

theorem cancel (a : ZT n) (D : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] multiply (multiplier D) (normalize a D) ≐ normalize a one := by
  have h := represents_multiply _ _ _ _ _ _ (normalize_preserves_value (ZT.ofNat D) one (le_refl one))
    (normalize_preserves_value a D hd)
  exact RationalFiniteSum.canonical_equal _ _ _ _ _ _ (multiply_guard _ _)
    (normalize_well_formed _ _ (le_refl one)) h (normalize_preserves_value a one (le_refl one))
    (Common.one_le_mul _ _ (le_refl one) hd) (le_refl one) (by ipra_lc)

theorem target (F H m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] qmul (embed (multiplier (scale F H m)))
      (embed (exactMoment (moments F m) (vector H m) m i)) ≐ observed (packet F H m) i := by
  have e : Γ ⊢[PRAAx] normalize (signed (packet F H m) i) (scale F H m) ≐
      exactMoment (moments F m) (vector H m) m i :=
    clear_at _ _ _ (table_length _ _ _ _) hi (exact_well_formed _ _ _ _ hi)
  ipra_rw [← e]
  exact (embed_multiply _ _).eqSymm.eqTrans (embed_congr (cancel _ _ (scale_positive _ _ _)))

theorem eighth (F H m B i : PTm n) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m)
    (e : Γ ⊢[PRAAx] tracks B (moments F m) m (pred (m+m)) (precision F H m)) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (embed (multiplier (scale F H m))) (moment B (vector H m) m i))
      (observed (packet F H m) i) one (num 8) := by
  have hd : Γ ⊢[PRAAx] le one (precision F H m) := Common.one_le_succ _
  have h := short_comparison _ _ (vector H m) _ _ _ hb hi hd e
  have r := multiply_error _ _ _ _ _ _ hd (bound (multiplier (scale F H m))) h
  refine distance_congr (.eqRefl _) (target _ _ _ _ hi) (.eqRefl _) (.eqRefl _) ?_
  exact distance_radius_mono _ _ _ _ _ _ hd (by ipra_pos)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (le_succ_self _)) r

#print axioms cancel
#print axioms target
#print axioms eighth

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
