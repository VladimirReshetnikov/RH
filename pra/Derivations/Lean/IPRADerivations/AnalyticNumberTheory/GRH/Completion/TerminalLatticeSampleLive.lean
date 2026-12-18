import IPRADerivations.Analysis.Polynomials.Evaluation.RationalCoefficientSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleCommon

/-! Compute the two live coefficient indices from the original lists.
Gamma needs no nonvanishing test when there are no auxiliary columns. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open RationalCoefficientSearch (index subst_index index_le zero_before nonzero_at_index)
open RationalGaussianEmbedding (embed_congr embed_recode)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open GaussianRationalHorner (evaluate qzero)
open TerminalTraceGram (Data)
open TerminalQuotientKernel (zeroAt)
open TerminalCrossScalar (rows subst_rows)
open TerminalLatticeCyclic (normalized subst_normalized normalized_at)

theorem witness_of_nonzero {n : ℕ} {Γ : List (Fm PTm n)} (P m : PTm n)
    (h : Γ ⊢[PRAAx] neg (zeroAt (rows (normalized P m) m) m)) :
    Γ ⊢[PRAAx] witness P m (index P m) := by
  ipra_cases (lt_or_eq_of_le (index_le P m)) as [hit,miss] with [h]
  · exact .andI hit (nonzero_at_index hit)
  · refine .botE _ (h.impE ?_)
    unfold zeroAt
    ipra_enter [hi] with [miss] using [subst_index,subst_normalized,subst_rows]
    have e := (embed_congr ((TerminalLatticeSource.singleton (normalized (Syn.shift P) _) _ _ hi).eqTrans
      (normalized_at _ _ _ hi))).eqTrans (embed_recode _)
    exact e.eqTrans (zero_before (lt_congr (.eqRefl _) miss.eqSymm hi))

variable {Γ : List (Fm PTm 1)} (a : Data 1) (L r : PTm 1)

def gammaIndex := index (polynomial L a.gamma) a.degree
def volumeIndex := index (polynomial L a.volume) a.degree

theorem live_of_nonzero
    (g : Γ ⊢[PRAAx] monus a.columns r ≐ zero ⋎ neg (zeroAt (fixed a L r).G a.degree))
    (v : Γ ⊢[PRAAx] neg (zeroAt (fixed a L r).Z a.degree)) :
    Γ ⊢[PRAAx] liveEntries a L r (gammaIndex a L) (volumeIndex a L) := by
  refine .andI ?_ (witness_of_nonzero _ _ v)
  ipra_cases g as [empty,active]
  · exact .orI₁ empty
  · exact .orI₂ (witness_of_nonzero _ _ active)

theorem live_of_values (x y : PTm 1)
    (g : Γ ⊢[PRAAx] monus a.columns r ≐ zero ⋎
      neg (evaluate (scalarRows (fixed a L r).G a.degree) x ≐ qzero))
    (v : Γ ⊢[PRAAx] neg (evaluate (scalarRows (fixed a L r).Z a.degree) y ≐ qzero)) :
    Γ ⊢[PRAAx] liveEntries a L r (gammaIndex a L) (volumeIndex a L) := by
  refine live_of_nonzero a L r ?_ (value_detects _ _ _ v)
  ipra_cases g as [empty,active]
  · exact .orI₁ empty
  · exact .orI₂ (value_detects _ _ _ active)

theorem live_of_detected (B i j k : PTm 1) (h : Γ ⊢[PRAAx] detected (fixed a L r) B i j k) :
    Γ ⊢[PRAAx] liveEntries a L r (gammaIndex a L) (volumeIndex a L) := by
  unfold detected at h
  ipra_rcases h as ⟨_,hj,hk,_,g,v⟩
  exact live_of_nonzero a L r (.orI₂ (sample_detects _ _ _ _ hj g)) (sample_detects _ _ _ _ hk v)

#print axioms witness_of_nonzero
#print axioms live_of_nonzero
#print axioms live_of_values
#print axioms live_of_detected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
