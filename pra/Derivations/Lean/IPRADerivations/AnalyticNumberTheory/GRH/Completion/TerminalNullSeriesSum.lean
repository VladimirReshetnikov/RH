import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesTable

/-! Transfer entrywise agreement to the entire rational series,
including every padded zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private input_next from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linearCell (p D I W N A J B m R k r H s : PTm n) :=
  let T := seriesStride p N J m R H
  xiCell p D I W N A J B m R k r (quo s T) (rem s T)
ipra_subst linearCell

def seriesAgreement (p V D I W N A J B m R k r H L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (seriesCount p N J m R H)) ⟶
    linearCell (Syn.shift p) (Syn.shift D) (Syn.shift I) (Syn.shift W) (Syn.shift N)
      (Syn.shift A) (Syn.shift J) (Syn.shift B) (Syn.shift m) (Syn.shift R)
      (Syn.shift k) (Syn.shift r) (Syn.shift H) (var 0) ≐
    powerTerm (Syn.shift p) (Syn.shift V) (Syn.shift D) (entry (Syn.shift L) (var 0)))

theorem series_power_sum (p V D I W N A J B m R k r H L : PTm n)
    (hr : Γ ⊢[PRAAx] le (succ (H*N)) R) (hk : Γ ⊢[PRAAx] lt k R)
    (h : Γ ⊢[PRAAx] seriesAgreement p V D I W N A J B m R k r H L) :
    Γ ⊢[PRAAx] TerminalJetExponential.series p D I W (xiTable p N A J B m) N k r H ≐
      powerSum p V D L (seriesCount p N J m R H) := by
  refine (expand_series _ _ _ _ _ _ _ _ _ _ _ _ _ hr hk).eqTrans ?_
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [hs] using [subst_pairT,subst_seriesData,subst_seriesWidth,subst_xiRowsData,
    subst_xiChoices,subst_powerData,subst_seriesCount]
  unfold seriesAgreement at h
  have eq := h.allOpen
  simp only [Syn.shift,subst_seriesCount] at eq
  exact (xi_series_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
    ((eq.wk.impE hs).eqTrans (power_body_at _ _ _ _ _).eqSymm)

#print axioms series_power_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
