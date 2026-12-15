import IPRADerivations.Algebra.FiniteSeries.RationalCyclotomicFourier

/-! # Exact Fourier reads imply agreement modulo the all-ones vector -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8100

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis
open RationalNaturalFractions (subst_unitWeight)
open RationalDivision (subtract_congr subtract_self)
open RationalGaussianEmbedding (scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exact_read_difference (s d L A B r e t c Z i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (succ s))
    (h : Γ ⊢[PRAAx] coordinateWordReads s d L A B r e t c Z) :
    Γ ⊢[PRAAx] entryDifference Z (wordReadVector (succ s) A (readParams d L B r e t c)) i ≐
      scalarZero := by
  ipra_specialize h at i as eq with [hi] using [coordinateWordReads,subst_entry,subst_unitWeight,
    subst_wordPowerRead,subst_rationalWordTable]
  exact (subtract_congr eq (word_read_vector_at _ _ _ _ _ _ _ _ _ _ hi)).eqTrans (subtract_self _)

theorem exact_read_constant (s d L A B r e t c Z : PTm n)
    (h : Γ ⊢[PRAAx] coordinateWordReads s d L A B r e t c Z) :
    Γ ⊢[PRAAx] constantDifference (succ s) Z
      (wordReadVector (succ s) A (readParams d L B r e t c)) := by
  unfold constantDifference
  ipra_enter [hi] with [h] using [subst_entryDifference,subst_wordReadVector,subst_readParams,
    subst_coordinateWordReads]
  exact (exact_read_difference _ _ _ _ _ _ _ _ _ _ _ hi h).eqTrans
    (exact_read_difference _ _ _ _ _ _ _ _ _ _ zero (Common.one_le_succ _) h).eqSymm

theorem cyclotomic_of_fourier_reads (s d L V B r e t c Y : PTm n)
    (h : Γ ⊢[PRAAx] fourierWordReads s d L V B r e t c Y) :
    Γ ⊢[PRAAx] cyclotomicReads (succ s) (wordBlock d L) V Y (readParams d L B r e t c) := by
  unfold cyclotomicReads
  ipra_enter [hi] using [subst_constantDifference,subst_phaseTransform,subst_wordReadVector,
    subst_readParams,subst_phaseRows,subst_wordBlock,subst_entry]
  have read := h.allOpen.wk.impE hi
  simp only [Syn.shift,PTm.subst_succ] at read
  exact exact_read_constant _ _ _ _ _ _ _ _ _ _ read

#print axioms cyclotomic_of_fourier_reads

end LeanProofs.IPRA.Algebra.FiniteSeries
