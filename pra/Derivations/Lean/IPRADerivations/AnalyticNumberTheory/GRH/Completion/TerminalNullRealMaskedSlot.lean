import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRealMask

/-! Keep the exponential data only at supported indices. The masked
scalar jet is exactly the real component of the full Gaussian jet,
so a cross-product comparison transfers unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (natScale)
open GaussianRationalFiniteSum (sum)
open RationalGaussianEmbedding (embed scalarZero)
open TerminalFillingTraceLabelCounts (traceHeightSum degreeCounts)
open TerminalJetDivisibility (coefficient exponents exponents_at factorialTerms factorial_terms_at multiFact)
open RationalNormalForm (normalize_fixed_point)
open RationalFiniteSum (sum_well_formed)
open RationalSupMetric (subst_numeratorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slotSeries (N S V r : PTm 1) (G : PTm 2) :=
  supportedSeries (slotFilling N S V r) r (traceHeightSum V r r) G

theorem slot_series_at (N S V r j : PTm 1) (G : PTm 2) :
    inst2 (slotSeries N S V r G) j (var 0) =
      supportedScalar (coefficient (slotFilling N S V r) r (traceHeightSum V r r) j) (inst2 G j (var 0)) := by
  simp only [slotSeries,supported_series_at,slot_inst]

theorem slot_series_real {Δ : List (Fm PTm 1)} (Q N S V r : PTm 1) (G : PTm 2) :
    Δ ⊢[PRAAx] slotJet Q N S V r (slotSeries N S V r G) ≐ fstT (gaussianSlotJet Q N S V r G) := by
  let d := traceHeightSum V r r
  let U := slotCount Q N
  have masked := supported_sum (Γ := Δ) (slotFilling N S V r) r d (factorialTerms (exponents d U) U) G
    (slotTerms N S V r) (var 0 : PTm 1)
  have pair := gaussian_slot_pair (Δ := Δ) Q N S V r (slotSeries N S V r G)
  exact (fst_pair _ _).eqSymm.eqTrans (congrFst (pair.eqSymm.eqTrans masked))

theorem slot_match {Δ : List (Fm PTm 1)} (p H W z Q N S V r : PTm 1) (G : PTm 2)
    (h : Δ ⊢[PRAAx] matchesJet p H W z (fstT (gaussianSlotJet Q N S V r G))) :
    Δ ⊢[PRAAx] matchesJet p H W z (slotJet Q N S V r (slotSeries N S V r G)) := by
  unfold matchesJet
  ipra_rw [slot_series_real Q N S V r G] using
    [Foundations.GapDecision.subst_zabs,subst_denominatorOf,subst_numeratorOf]
  exact h

#print axioms slot_series_at
#print axioms slot_series_real
#print axioms slot_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
