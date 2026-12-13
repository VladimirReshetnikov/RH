import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedDivisor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointIdentification

/-! Apply the exact mixed trace identity to the Gram, gamma and
volume product. Read the charged rational power on the original
table while evaluating the three constituent operators separately
in the common model. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open RationalGaussianEmbedding (embed embed_congr)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalIndexSplit (dilate subst_dilate)
open TerminalLatticePolynomial (annihilator exactTraces mapped corrected adjusted factors subst_factors
  charge_map vector_root)
open TerminalLatticeBlocks (seed repeatMatrix repeat_same repeat_adjusted repeat_annihilator scaled_model)
open TerminalLatticeMixed (action charged exactMoment orbit)
open TerminalCorrectedElement (element shaped)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem intrinsic_map (c A F D G V s m u : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (f : Γ ⊢[PRAAx] annihilator F A s m) :
    Γ ⊢[PRAAx] mapped (inputs A s m) (lift (action c F (element F D G V m u) m) m)
      (repeatMatrix (adjusted c A D G V s m u) s) (s*s) m := by
  have r := vector_root F _ (seed s) _ m hm (repeat_annihilator _ _ _ _ hs f)
  have t := corrected _ _ _ D G V _ _ u hm len hf r
  have y := charge_map c _ _ _ _ _ _ hm hf (shaped _ _ _ _ _ _) t
  exact chain y (post _ _ (flip (repeat_adjusted _ _ _ _ _ _ _ _ hs)))

theorem intrinsic_trace (T c A F D G V s m u L i j : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j L)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (t : Γ ⊢[PRAAx] exactTraces A s T m)
    (f : Γ ⊢[PRAAx] annihilator F A s m) :
    Γ ⊢[PRAAx] embed (charged c (cell (targets T F (element F D G V m u) m L) i j) j) ≐
      mixed A (adjusted c A D G V s m u) s i j := by
  have h := intrinsic_map c _ _ D G V _ _ u hs (le_trans (Common.one_le_succ _) hi) len hf f
  exact (embed_congr (charged_target _ _ _ _ _ _ _ _ hi hj)).eqTrans (exact_mixed _ _ _ _ _ _ _ _ hs hi t h)

theorem charged_map (c A W F D G V s m u : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (f : Γ ⊢[PRAAx] annihilator F (lift A s) s m)
    (z : Γ ⊢[PRAAx] same (factors (lift A s) D G V s m u) (lift W s) s s) :
    Γ ⊢[PRAAx] mapped (inputs (lift A s) s m) (lift (action c F (element F D G V m u) m) m)
      (repeatMatrix (lift (dilate c W s) s) s) (s*s) m := by
  exact chain (intrinsic_map c _ _ D G V _ _ u hs hm len hf f)
    (post _ _ (repeat_same hs (scaled_model _ _ _ _ _ _ _ _ _ z)))

theorem charged_trace (T c A W F D G V s m u L i j : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j L)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (t : Γ ⊢[PRAAx] exactTraces (lift A s) s T m)
    (f : Γ ⊢[PRAAx] annihilator F (lift A s) s m)
    (z : Γ ⊢[PRAAx] same (factors (lift A s) D G V s m u) (lift W s) s s) :
    Γ ⊢[PRAAx] embed (charged c (cell (targets T F (element F D G V m u) m L) i j) j) ≐
      mixed (lift A s) (lift (dilate c W s) s) s i j := by
  have h := charged_map c _ _ _ _ _ _ _ _ _ hs (le_trans (Common.one_le_succ _) hi) len hf f z
  exact (embed_congr (charged_target _ _ _ _ _ _ _ _ hi hj)).eqTrans (exact_mixed _ _ _ _ _ _ _ _ hs hi t h)

#print axioms intrinsic_map
#print axioms intrinsic_trace
#print axioms charged_map
#print axioms charged_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint
