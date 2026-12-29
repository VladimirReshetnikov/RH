import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTraceTail
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSplitApproximation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalTailComparison

/-! # Trace approximation through a common finite expansion

Use a single table and a single central weight across all tested
residues. It suffices to compare the original trace with a finite
sum, the split sum with the retained terms, and to bound the tail.
The cutoff is allowed to depend on the required precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 26700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (splitIntegrals splitCoverage centralUnits pieceModulus signatureWeight
  traceMask tailData subst_tailData expansionRows traceMask_tail)
open RationalFiniteSum (tailComparison subst_tailComparison)
open GaussianRationalMetric (subst_bounded)
open RationalDivision (subst_subtract)
open RationalGaussianEmbedding (subst_embed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F D G B W E : PTm 2}
  {q p d f l s X Y j r t a L x u C N w z T : PTm n}

def traceExpansion (F D G B W E : PTm 2) (q p d f l s X Y j r t a L x u C N w z T : PTm n) :=
  Fm.all (lt (var 0) (Tuple.total (Syn.shift q) (Syn.shift d) one) ⟶
    tailComparison W E (traceMask F G B) (Syn.shift L) (Syn.shift N)
      (pairT (var 0) (Syn.shift w)) (pairT (var 0) (Syn.shift z))
      (tailData (Syn.shift q) (Syn.shift a) (Syn.shift d) (Syn.shift L) (Syn.shift x))
      (fixedTrace (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift l)
        (Syn.shift s) (Syn.shift X) (Syn.shift Y) (Syn.shift j) (Syn.shift r) (Syn.shift t) (var 0))
      (splitSum F D G B (Syn.shift q) (Syn.shift a) (Syn.shift d) (Syn.shift L) (Syn.shift x)
        (Syn.shift u) (Syn.shift C) (tupleDual (Syn.shift q) (Syn.shift d) (var 0))) (Syn.shift T))

ipra_subst traceExpansion [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_tailComparison,
  subst_pairT,subst_tailData,subst_fixedTrace,subst_splitSum,subst_tupleDual]

theorem traceExpansion.error (hf : Γ ⊢[PRAAx] field q d) (ht : Γ ⊢[PRAAx] le one T)
    (cover : Γ ⊢[PRAAx] splitCoverage F G B q a d L x)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B q a d L x)
    (rows : Γ ⊢[PRAAx] expansionRows G q d L N x)
    (e : Γ ⊢[PRAAx] traceExpansion F D G B W E q p d f l s X Y j r t a L x u C N w z T) :
    Γ ⊢[PRAAx] splitTraceError F D G B q p d f l s X Y j r t a L x u C T := by
  have k := traceMask_tail hf.andE₂.andE₂ cover tab rows
  unfold splitTraceError
  ipra_enter [hv] with [ht,k] using [RationalFiniteSum.subst_tailMask,subst_tailData,
    subst_bounded,subst_embed,subst_subtract,subst_fixedTrace,subst_splitSum,subst_tupleDual]
  exact tailComparison.bound ht k (e.allOpen.wk.impE hv)

theorem traceApproximation_of_expansion (hf : Γ ⊢[PRAAx] field q d)
    (cover : Γ ⊢[PRAAx] splitCoverage F G B q a d L x)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B q a d L x)
    (rows : Γ ⊢[PRAAx] expansionRows G q d L N x)
    (c : Γ ⊢[PRAAx] centralUnits D (pieceModulus q a) d u)
    (e : Γ ⊢[PRAAx] traceExpansion F D G B W E q p d f l s X Y j r t a L x u C N w z
      (traceScale q p d f l s X Y j r t)) :
    Γ ⊢[PRAAx] traceApproximation F residueProgram
      (massEntries (unitDensity (signatureWeight D)) (splitTerms G B)) q p d f l s X Y j r t :=
  traceApproximation_of_mass hf (splitTerms_valid C hf.andE₂.andE₂ hf.andE₂.andE₁ tab c)
    (splitTraceError.mass hf (traceExpansion.error hf (traceScale_pos _ _ _ _ _ _ _ _ _ _ _) cover tab rows e))

#print axioms traceExpansion.error
#print axioms traceApproximation_of_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
