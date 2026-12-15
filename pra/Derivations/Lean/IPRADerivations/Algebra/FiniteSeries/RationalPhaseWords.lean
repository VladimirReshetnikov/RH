import IPRADerivations.Algebra.FiniteSeries.RationalPhaseRows
import IPRADerivations.Algebra.FiniteSeries.RationalTraceFamily

/-! # A cyclic phase commutes with coordinate word reads

Read the unshifted coefficient matrix once. The very same power of
the common series and the same divisor work at every shifted phase. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply_guard recode)
open RationalNaturalFractions (unitWeight subst_unitWeight)
open private response_congr from IPRADerivations.Algebra.FiniteSeries.RationalTraceFamily

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phaseVector (m k Z : PTm n) := rationalProduct (cyclicTensor m) m (rationalBasis m k) Z
ipra_subst phaseVector [subst_rationalProduct,subst_cyclicTensor,subst_rationalBasis]

private theorem normalize_read {a b c : PTm n} (h : Γ ⊢[PRAAx] a ≐ unitWeight b c) :
    Γ ⊢[PRAAx] recode a ≐ unitWeight b c := by
  ipra_rw [h] using [recode,RationalIntegerNormalization.subst_normalize,
    RationalSupMetric.subst_numeratorOf,RationalSupMetric.subst_denominatorOf]
  exact RationalNormalForm.normalize_fixed_point _ (multiply_guard _ _)

theorem phase_word_at (s d L N k Y B r e t c Z j : PTm n)
    (hk : Γ ⊢[PRAAx] lt k (succ s)) (hj : Γ ⊢[PRAAx] lt j (succ s))
    (h : Γ ⊢[PRAAx] coordinateWordReads s d L (phaseRows (succ s) N zero Y) B r e t c Z) :
    Γ ⊢[PRAAx] entry (phaseVector (succ s) k Z) (rem (k+j) (succ s)) ≐
      unitWeight (wordPowerRead d L (rationalWordTable d L
        (entry (phaseRows (succ s) N k Y) (rem (k+j) (succ s)))) B r e t) c := by
  ipra_specialize h at j as v with [hj] using [coordinateWordReads,subst_entry,subst_unitWeight,
    subst_wordPowerRead,subst_rationalWordTable]
  exact (cyclic_basis_rotation _ _ _ _ hk hj).eqTrans
    ((normalize_read v).eqTrans (response_congr _ _ _ _ _ _ _ (phase_rows_rotate _ _ _ _ _ hk hj).eqSymm))

private theorem phase_word_at_output (s d L N k Y B r e t c Z l : PTm n)
    (hk : Γ ⊢[PRAAx] lt k (succ s)) (hl : Γ ⊢[PRAAx] lt l (succ s))
    (h : Γ ⊢[PRAAx] coordinateWordReads s d L (phaseRows (succ s) N zero Y) B r e t c Z) :
    Γ ⊢[PRAAx] entry (phaseVector (succ s) k Z) l ≐
      unitWeight (wordPowerRead d L (rationalWordTable d L
        (entry (phaseRows (succ s) N k Y) l)) B r e t) c := by
  have idx := rotation_preimage _ _ _ hk hl
  have bound := rotation_index _ (monus (succ s) k) l hl
  exact (entry_congr (.eqRefl _) idx.eqSymm).eqTrans
    ((phase_word_at _ _ _ _ _ _ _ _ _ _ _ _ _ hk bound h).eqTrans
      (response_congr _ _ _ _ _ _ _ (entry_congr (.eqRefl _) idx)))

theorem phase_word_reads (s d L N k Y B r e t c Z : PTm n)
    (hk : Γ ⊢[PRAAx] lt k (succ s))
    (h : Γ ⊢[PRAAx] coordinateWordReads s d L (phaseRows (succ s) N zero Y) B r e t c Z) :
    Γ ⊢[PRAAx] coordinateWordReads s d L (phaseRows (succ s) N k Y) B r e t c
      (phaseVector (succ s) k Z) := by
  unfold coordinateWordReads
  ipra_enter [hl] with [hk,h] using [subst_coordinateWordReads,subst_phaseRows,subst_phaseVector,
    subst_entry,subst_unitWeight,subst_wordPowerRead,subst_rationalWordTable]
  exact phase_word_at_output _ _ _ _ _ _ _ _ _ _ _ _ _ hk hl h

#print axioms phase_word_reads

end LeanProofs.IPRA.Algebra.FiniteSeries
