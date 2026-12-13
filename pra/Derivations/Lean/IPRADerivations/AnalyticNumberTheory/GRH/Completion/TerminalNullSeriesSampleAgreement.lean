import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleShape
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendAlignedPower

/-! Empty entries have zero scalar at every sample weight, so they
agree with every proposed template. A surviving key fixes the fraction. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalArithmetic (multiply subst_multiply select_zero select_one)
open RationalAlgebra (multiply_congr)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem shared_zero (w A H s : PTm n)
    (hs : Γ ⊢[PRAAx] lt s H) (h : Γ ⊢[PRAAx] entry A s ≐ emptyPack) :
    Γ ⊢[PRAAx] powerScalar (samplePack w A H s) ≐ scalarZero := by
  refine (reweight_scalar _ _ _ (sample_live w A H s hs)).eqTrans ?_
  unfold sampleScalar
  ipra_rw [h] using [subst_multiply,subst_powerScalar]
  exact (multiply_congr (.eqRefl w) (pack_scalar _ _ _ _ _ _)).eqTrans (multiply_zero_right _)

theorem shared_agrees (p V D w A H s b : PTm n)
    (hs : Γ ⊢[PRAAx] lt s H) (h : Γ ⊢[PRAAx] sharedOrEmpty (entry A s) b) :
    Γ ⊢[PRAAx] agreesWith p V D (samplePack w A H s) b := by
  unfold sharedOrEmpty at h
  ipra_cases h as [z,e] with [hs]
  · ipra_rw [sample_live w A H s hs] using [subst_agreesWith]
    unfold agreesWith
    refine (reweight_term _ _ _ _ _).eqTrans
      (Prf.eqTrans ?_ (multiply_congr (pack_scalar _ _ _ _ _ _) (.eqRefl _)).eqSymm)
    unfold sampleScalar
    ipra_rw [z] using [subst_multiply,subst_powerScalar,subst_blendFactor]
    have z' := (multiply_congr (.eqRefl w) (pack_scalar zero zero zero zero zero scalarZero
      (Γ := (entry A s ≐ emptyPack) :: Γ))).eqTrans (multiply_zero_right _)
    exact ((multiply_congr z' (.eqRefl _)).eqTrans (multiply_zero_left _)).eqTrans
      ((multiply_congr z' (.eqRefl _)).eqTrans (multiply_zero_left _)).eqSymm
  refine sample_agrees _ _ _ _ _ _ _ _ (.impI ?_)
  ipra_rw [e.wk.eqSymm] using [subst_blendFactor]
  exact (key_factor _ _ _ _).eqSymm

#print axioms shared_zero
#print axioms shared_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
