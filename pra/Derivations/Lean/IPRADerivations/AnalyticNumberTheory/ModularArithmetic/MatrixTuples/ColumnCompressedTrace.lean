import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCompressedComparison
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnOmissionTrace

/-! # Trace approximation from exact slot traces

The coarse comparison is exact before filtering. The entire
tolerance at the original level is available for the omitted
class tail and the error on rejected residue codes. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 35700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth signaturePrefix characteristicClasses deepLifts listedLiftArgs readingContext resolvedFamily sharedDepth
  levelExtension keyCount traceTable actionArgs multiplicativeAction commutingTest
  subst_characteristicClasses subst_signaturePrefix subst_readingContext subst_keyCount
  subst_listedLiftArgs subst_listedArgs subst_actionArgs subst_coarseIntegral coarseIntegral
  omissionEstimate)
open RationalMatrixAverages (traceDifferenceWeights differenceTable)
open RationalFiniteSum (near subst_near)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalMatrixHorner (companionCoefficients)
open RationalSplitColumn (unitBasisEigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H A B P Q K I Z F D O : PTm 2}
  {q p d f l s X Y j r t a L x E v h k R c U m y b V e z : PTm n}
  {u u' o o' S S' C C' J J' N M t₀ g b₀ e₀ H₁ H₂ D₁ D₂ : PTm n}

variable (hf : Γ ⊢[PRAAx] field q d)
    (alg : Γ ⊢[PRAAx] isRatField E v h)
    (prec : Γ ⊢[PRAAx] le (signatureDepth a d h) k)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow q k E v h R)
    (hd : Γ ⊢[PRAAx] le one (d*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H q E v d h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H q d h L x) a)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw q (signatureDepth a d h)) d m y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw q (signatureDepth a d h)) d m y U)
    (act' : Γ ⊢[PRAAx] multiplicativeAction B (pw q (signatureDepth a d h)) d e z)
    (comm' : Γ ⊢[PRAAx] commutingTest B (pw q (signatureDepth a d h)) d e z V)
    (pos : Γ ⊢[PRAAx] levelExtension A P q a d h u m y o S C U J)
    (neg : Γ ⊢[PRAAx] levelExtension B Q q a d h u' e z o' S' C' V J')
    (classes : Γ ⊢[PRAAx] characteristicClasses K I Z q d N M t₀)
    (front : Γ ⊢[PRAAx] signaturePrefix G Z q a d h L (readingContext q a d h v R x) M t₀)

include hf alg prec row hd fam depth act comm act' comm' pos neg classes front

theorem traceApproximation_of_exactSlotTraces
    (first : Γ ⊢[PRAAx] exactSlotTrace A q p d f j r t a h c U m y l X)
    (second : Γ ⊢[PRAAx] exactSlotTrace B q p d f j r t a h b V e z s Y)
    (est : Γ ⊢[PRAAx] omissionEstimates G K I (differenceTable (traceTable A) (traceTable B))
      F D O q d a h L (readingContext q a d h v R x) N M t₀
      (pairT (actionArgs c U m y) (actionArgs b V e z)) g b₀ e₀
      (two * traceScale q p d f l s X Y j r t)) :
    Γ ⊢[PRAAx] traceApproximation companionCoefficients residueProgram
      (listedMasses G H (differenceTable (traceTable A) (traceTable B))) q p d f l s X Y j r t := by
  have ht := Common.one_le_two_mul _ (traceScale_pos (Γ := Γ) q p d f l s X Y j r t)
  have diff := traceDifferenceWeights.canonical (Γ := Γ) (traceTable A) (traceTable B)
    (keyCount q a d h) (actionArgs c U m y) (actionArgs b V e z)
  refine traceApproximation_of_extensions hf alg prec row hd fam depth diff act comm act' comm' pos neg ?_
  have hp := hf.andE₂.andE₂
  have hd' := hf.andE₂.andE₁
  unfold coarseComparison
  ipra_enter [hi] with [hp,hd',ht,classes,front,first,second] using [Fermat.subst_prime,
    subst_characteristicClasses,subst_signaturePrefix,subst_exactSlotTrace,subst_near,subst_fixedTrace,
    subst_coarseIntegral,subst_keyCount,subst_listedLiftArgs,subst_listedArgs,subst_actionArgs,
    subst_readingContext,subst_tupleDual,subst_traceScale,subst_pairT]
  have rows := est.allOpen.wk.impE hi
  simp only [Syn.shift,subst_readingContext,subst_traceScale,PTm.subst_mul,InductTactics.subst_two,
    subst_pairT,subst_actionArgs] at rows
  have loss := omissionEstimate.retain hp hd' ht classes front rows
  exact near.congr (exactSlotTrace.difference first second hi)
    (coarseIntegral.listed G _ _ _ _ _ _ _ _ _ _ _ _).eqSymm loss

theorem traceApproximation_of_slotCompressions
    (first : Γ ⊢[PRAAx] slotCompression A q p d f j r t a h c U m y l X H₁ D₁)
    (second : Γ ⊢[PRAAx] slotCompression B q p d f j r t a h b V e z s Y H₂ D₂)
    (est : Γ ⊢[PRAAx] omissionEstimates G K I (differenceTable (traceTable A) (traceTable B))
      F D O q d a h L (readingContext q a d h v R x) N M t₀
      (pairT (actionArgs c U m y) (actionArgs b V e z)) g b₀ e₀
      (two * traceScale q p d f l s X Y j r t)) :
    Γ ⊢[PRAAx] traceApproximation companionCoefficients residueProgram
      (listedMasses G H (differenceTable (traceTable A) (traceTable B))) q p d f l s X Y j r t :=
  traceApproximation_of_exactSlotTraces hf alg prec row hd fam depth act comm act' comm' pos neg
    classes front (slotCompression.exactTrace first) (slotCompression.exactTrace second) est

#print axioms traceApproximation_of_exactSlotTraces
#print axioms traceApproximation_of_slotCompressions

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
