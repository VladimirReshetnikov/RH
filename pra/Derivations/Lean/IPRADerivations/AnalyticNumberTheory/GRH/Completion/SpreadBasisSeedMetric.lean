import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockIdentity
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityTensorBounds
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisIdentityInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisRotations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramSeedEntry

/-! # Euclidean metric on the empty source diagram

The marking has one coefficient, equal to one. Repeating this cell
therefore gives a Euclidean metric and a basis of squared length at most one. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockProjection (singleton_identity repeated_identity)
open RationalCyclicAction (commuting invariantFamily)
open RationalGaussianEmbedding (embed_one rational_equal_of_embed)
open RationalIndependentColumns (columnCap cap_metric_congr)
open RationalLiftChainExchange (metricGram_id_basis metricGram_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (subst_metricGram)
open RationalRowSpanGaussianEmbedding (matrix_lookup subst_matrix)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open SourceCoefficientReductionPivotMember (heightTotal)
open TerminalReferenceGram (count seed_dimensions seed_entry seed_index seed_length)
open TerminalSourceFamilyTable (columns)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S s f z B : PTm n}

theorem seed_metric (hc : Γ ⊢[PRAAx] columns S ≐ zero) :
    let D := cellDiagram S zero zero
    let d := columns S
    let m := count D d
    Γ ⊢[PRAAx] matEq (metric D d) (identityMat m) m m := by
  intro D d m
  have dim := seed_dimensions S hc
  have e := seed_entry S hc
  ipra_rw [dim.andE₁,dim.andE₂] at e using [subst_cell,subst_matrix]
  have t : Γ ⊢[PRAAx] lt zero one := le_refl one
  have a := (matrix_lookup _ one one zero zero t t).eqSymm.eqTrans (e.eqTrans embed_one.eqSymm)
  dsimp only [metric, m, d, D]
  ipra_rw [dim.andE₁,dim.andE₂] using [subst_matEq,subst_identityMat,subst_metricGram]
  exact matEq_trans (metricGram_congr_matEq (matEq_refl _ _ _)
    (singleton_identity (rational_equal_of_embed _ _ a))) (metricGram_id_basis _ _)

theorem seed_sum_metric {r : PTm n} (hc : Γ ⊢[PRAAx] columns S ≐ zero)
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S zero zero r) :
    Γ ⊢[PRAAx] matEq (sumMetric S zero zero r) (identityMat s) s s := by
  ipra_rw [dim] using [subst_matEq,subst_identityMat]
  exact repeated_identity _ (seed_metric hc)

theorem seed_rotations (hc : Γ ⊢[PRAAx] columns S ≐ zero)
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S zero zero (pw (succ z) f * B)) :
    let T := scalarMoves S zero zero z f B
    Γ ⊢[PRAAx] commuting T s f ⋏ invariantFamily (identityMat s) (identityMat s) T s s f := by
  intro T
  have form := matEq_trans (seed_sum_metric hc dim)
    (matEq_symm (metricGram_id_basis (identityMat s) s))
  have laws := scalar_laws dim (.eqRefl _) form
  exact .andI laws.andE₁ laws.andE₂.andE₂.andE₂

theorem seed_cap (hc : Γ ⊢[PRAAx] columns S ≐ zero)
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S zero zero (pw (succ z) f * B)) :
    let W := scalarBasis S zero zero (unitClasses S zero B) (unitFactors one f B) one f z B
    Γ ⊢[PRAAx] columnCap (identityMat s) W s s (natCode one) := by
  intro W
  have ht := le_congr (.eqRefl _) (seed_length S (Γ := Γ)).eqSymm (le_refl one)
  have room : Γ ⊢[PRAAx] degreeRoom S zero zero one f one one (one*f+heightTotal S zero) one := by
    refine .andI (seed_index _) (.andI ht (.andI ?_ (.andI (le_refl _) (.andI (le_refl _)
      (.andI (le_refl _) (.andI (le_refl _) ?_))))))
    · exact le_congr (zero_mul _).eqSymm (.eqRefl _) (zero_le _)
    · exact le_congr (Order.pw_one_base _).eqSymm (.eqRefl _) (le_refl _)
  have h := repeated_inputs (pw_one_le (Common.one_le_succ z) f)
    (inputs_of_short_list (Γ := Γ) PhiLower.prime_two (short_units S zero zero one f B (le_refl one)))
  exact cap_metric_congr (seed_sum_metric hc dim)
    (tested_classes PhiLower.prime_two dim room h).andE₂.andE₂.andE₁

#print axioms seed_metric
#print axioms seed_rotations
#print axioms seed_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
