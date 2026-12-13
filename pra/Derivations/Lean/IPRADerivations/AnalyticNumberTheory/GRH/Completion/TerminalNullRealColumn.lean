import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRealJet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullColumnJet

/-! Evaluate the direction jet with the full Gaussian filling
coefficients and the decoded coordinate factorial products. The
result literally pairs the scalar slot jet with imaginary zero. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gaussianSlotBody (Q N S V r : PTm 1) (G : PTm 2) : PTm 2 :=
  let d := traceHeightSum V r r
  let U := slotCount Q N
  gaussianJetBody (slotFilling N S V r) r d (factorialTerms (exponents d U) U) G

def gaussianSlotJet (Q N S V r : PTm 1) (G : PTm 2) : PTm 1 :=
  sum (gaussianSlotBody Q N S V r G) (slotTerms N S V r) (var 0)

theorem gaussian_slot_at (Q N S V r i : PTm 1) (G : PTm 2) :
    let d := traceHeightSum V r r
    let U := slotCount Q N
    let f := multiFact (degreeCounts (succ d) i U) U
    inst2 (gaussianSlotBody Q N S V r G) i (var 0) =
      qmul (natScale f (coefficient (slotFilling N S V r) r d i)) (embed (inst2 G i (var 0))) := by
  simp only [gaussianSlotBody,gaussian_jet_at,factorial_terms_at,exponents_at,slot_inst]

theorem gaussian_slot_pair {Δ : List (Fm PTm 1)} (Q N S V r : PTm 1) (G : PTm 2) :
    Δ ⊢[PRAAx] gaussianSlotJet Q N S V r G ≐ pairT (slotJet Q N S V r G) scalarZero := by
  let d := traceHeightSum V r r
  let U := slotCount Q N
  have h := embed_filling_jet (Γ := Δ) (slotFilling N S V r) r d
    (factorialTerms (exponents d U) U) G (slotTerms N S V r) (var 0 : PTm 1)
  exact h.eqSymm.eqTrans (congrPairT (normalize_fixed_point _ (sum_well_formed _ _ _)) (.eqRefl _))

#print axioms gaussian_slot_at
#print axioms gaussian_slot_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
