import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendAddress

/-! For a fixed output slot only the value of the power fraction
must agree with the template. The record encodings may differ. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (subst_sum)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalArithmetic (select subst_select select_zero select_one)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def agreesWith (p R D u b : PTm n) :=
  powerTerm p R D u ≐ multiply (powerScalar u) (blendFactor p R D b)
ipra_subst agreesWith

theorem sample_agrees (p R D w V t j b : PTm n)
    (h : Γ ⊢[PRAAx] lt j t ⟶ blendFactor p R D (entry V j) ≐ blendFactor p R D b) :
    Γ ⊢[PRAAx] agreesWith p R D (samplePack w V t j) b := by
  ipra_cases (lt_or_le j t) as [live,late] with [h]
  · ipra_rw [sample_live w V t j live] using [subst_agreesWith]
    unfold agreesWith
    refine (reweight_term _ _ _ _ _).eqTrans (multiply_congr ?_ (h.impE live))
    exact (pack_scalar _ _ _ _ _ _).eqSymm
  ipra_rw [sample_inactive w V t j late] using [subst_agreesWith]
  unfold agreesWith
  exact (empty_pack_term _ _ _).eqTrans ((multiply_congr (pack_scalar _ _ _ _ _ _)
    (.eqRefl _)).eqTrans (TerminalJetExponential.multiply_zero_left _)).eqSymm

def scalarMatrix (f : PTm 3) := powerScalar f

theorem scalar_matrix_at (f : PTm 3) (i j t : PTm n) :
    inst3 (scalarMatrix f) i j t = powerScalar (inst3 f i j t) := by
  simp only [inst3,scalarMatrix,subst_powerScalar]

def columnScalar (f : PTm 3) (r t j : PTm n) :=
  RationalFiniteFubini.column (scalarMatrix f) j r t
ipra_subst columnScalar

#print axioms sample_agrees
#print axioms scalar_matrix_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
