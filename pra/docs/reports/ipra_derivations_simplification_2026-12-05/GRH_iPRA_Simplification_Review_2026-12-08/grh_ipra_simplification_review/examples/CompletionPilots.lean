import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartRecentringExpansion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelNodesIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelNodesWeighted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedVertexCapGoal

/-!
# Proposed Completion refactoring pilots

Snapshot: 03f1cb4ca1db4a18a1c9b70b7d5c26127a741011.
Status: SOURCE-REVIEWED, NOT COMPILED. This environment has no Lean/lake executable.
These are additive experiments with new declaration names, not a tested patch.
In particular, the QSum pilot may require adjustments to wrapper normalization.
No `sorry`, `admit`, or added axiom is used in the proposed source.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CompletionReviewPrototypes

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qadd canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalFubini (row column)
open PrimeRemainderPositiveLaplaceMoments (matrix)
open ChartRecentringBinomial (chartMatrix chart_matrix_at)
open ChartRecentringExpansion (expansionMatrix expansionData expansion_at)
open CompletionInput (divisor divisorContext cutoff_ge divisor_pos)
open RetainedCharacterPerronGRHEndpoint (reportCutoff)
open RetainedCountedMarginGoal (RetainedSourceCircleCap)
open RetainedVertexCapCircle (source_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- QSum pilot for ChartRecentringExpansion.row_scaled, lines 102-111.
Expected pointwise goal after QSum readback is the reverse of expansion_at,
with chartMatrix interpreted by chart_matrix_at. This is not yet elaborated.
-/
theorem row_scaled_short (weight argument : PTm 2) (e L M y v : PTm n) :
    Γ ⊢[PRAAx] qmul (column (matrix weight argument) e M y) (row chartMatrix e L v) ≐
      row (expansionMatrix weight argument) e L (expansionData M y v) := by
  ipra_qsum_congr using [expansionData]
  rw [chart_matrix_at]
  exact (expansion_at weight argument (Syn.shift e) (var 0)
    (Syn.shift M) (Syn.shift y) (Syn.shift v)).eqSymm

/-- Algebra pilot for KernelNodesIdentity.regroup, lines 147-149. -/
theorem regroup_short (w R m h : PTm n) :
    Γ ⊢[PRAAx] qmul w (qmul R (qmul m h)) ≐ qmul (qmul R (qmul w m)) h := by
  ipra_gauss_eq

/-- Algebra pilot for KernelNodesIdentity.regroup_exp, lines 152-153. -/
theorem regroup_exp_short (R w m E : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul R (qmul w m)) E ≐ qmul R (qmul (qmul w E) m) := by
  ipra_gauss_eq

/-- API-preserving shape of the legacy split wrapper. -/
theorem split_from_representations_alias (a b X A B U E : PTm n)
    (hE : Γ ⊢[PRAAx] le one E)
    (ha : Γ ⊢[PRAAx] GaussianRationalHorner.represents a A E)
    (hb : Γ ⊢[PRAAx] GaussianRationalHorner.represents b B E)
    (hX : Γ ⊢[PRAAx] GaussianRationalHorner.represents X U E)
    (hXc : Γ ⊢[PRAAx] canonical X) :
    Γ ⊢[PRAAx] X ≐ qadd (qsub a b) (qsub (qadd b X) a) :=
  KernelNodesWeighted.split a b X hXc

/-- API-preserving shape of the legacy difference wrapper. -/
theorem difference_from_representations_alias (a b X A B U E : PTm n)
    (hE : Γ ⊢[PRAAx] le one E)
    (ha : Γ ⊢[PRAAx] GaussianRationalHorner.represents a A E)
    (hb : Γ ⊢[PRAAx] GaussianRationalHorner.represents b B E)
    (hX : Γ ⊢[PRAAx] GaussianRationalHorner.represents X U E) :
    Γ ⊢[PRAAx] qsub X (qsub (qadd b X) a) ≐ qsub a b :=
  KernelNodesWeighted.difference a b X

/-- Common report-range fact currently copied into five Completion proofs. -/
theorem cutoff_double_ge :
    divisorContext ⊢[PRAAx] le (num 100) (two * reportCutoff) :=
  le_trans cutoff_ge
    (le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right reportCutoff Common.one_le_two))

/-- Pure assembly pilot: retains base scale N when the evaluated cutoff is 2N. -/
theorem source_caps_at_cutoffs_short :
    RetainedSourceCircleCap divisorContext reportCutoff reportCutoff divisor ∧
      RetainedSourceCircleCap divisorContext reportCutoff (two * reportCutoff) divisor :=
  ⟨source_cap _ _ _ divisor_pos cutoff_ge cutoff_ge,
   source_cap _ _ _ divisor_pos cutoff_ge cutoff_double_ge⟩

#print axioms row_scaled_short
#print axioms regroup_short
#print axioms regroup_exp_short
#print axioms split_from_representations_alias
#print axioms difference_from_representations_alias
#print axioms cutoff_double_ge
#print axioms source_caps_at_cutoffs_short

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CompletionReviewPrototypes
