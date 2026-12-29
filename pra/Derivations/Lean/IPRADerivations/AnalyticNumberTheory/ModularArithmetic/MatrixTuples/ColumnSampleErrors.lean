import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnChartError
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSplitApproximation
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedDistance

/-! # Trace approximation from finite weighted samples

Keep the samples fixed over the coarse residues. Spend half of the
precision on the coarse trace and divide the other half over the
records. No estimate on the number of samples is needed here. -/

set_option autoImplicit false
set_option maxHeartbeats 1390000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (splitIntegrals subst_splitIntegrals pieceLimit subst_pieceLimit
  centralUnits pieceModulus signatureWeight coarseIntegral subst_coarseIntegral
  chartSupport weightedSupport subst_weightedSupport)
open RationalFiniteSum (near subst_near)
open RationalGaussianEmbedding (bounded_abs_iff subst_embed)
open GaussianRationalMetric (subst_bounded)
open RationalDivision (subst_subtract)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F D G B K W : PTm 2}
  {q p d f l s X Y j r t a L x N y w u C T : PTm n}

def sampleErrors (F D G B K W : PTm 2) (q p d f l s X Y j r t a L x N y w u C T : PTm n) :=
  let Z := tupleDual (Syn.shift q) (Syn.shift d) (var 0)
  let h := two * Syn.shift T
  Fm.all (lt (var 0) (Tuple.total (Syn.shift q) (Syn.shift d) one) ⟶
    (near (fixedTrace (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift l)
        (Syn.shift s) (Syn.shift X) (Syn.shift Y) (Syn.shift j) (Syn.shift r) (Syn.shift t) (var 0))
      (coarseIntegral K W (Syn.shift q) (Syn.shift d) (Syn.shift N) (Syn.shift y) (Syn.shift w) Z) h ⋏
    chartError F D G B K W (Syn.shift q) (Syn.shift a) (Syn.shift d) (Syn.shift L)
      (Syn.shift x) (Syn.shift N) (Syn.shift y) (Syn.shift w) (Syn.shift u) (Syn.shift C) Z
      (succ (Syn.shift L * pieceLimit (Syn.shift q) (Syn.shift a) (Syn.shift d)) * h)))

ipra_subst sampleErrors [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_near,
  subst_fixedTrace,subst_coarseIntegral,subst_tupleDual,subst_chartError,subst_pieceLimit]

theorem sampleErrors.split (hp : Γ ⊢[PRAAx] prime q) (ht : Γ ⊢[PRAAx] le one T)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B q a d L x)
    (cover : Γ ⊢[PRAAx] weightedSupport F G B K W q a d L x N y w)
    (e : Γ ⊢[PRAAx] sampleErrors F D G B K W q p d f l s X Y j r t a L x N y w u C T) :
    Γ ⊢[PRAAx] splitTraceError F D G B q p d f l s X Y j r t a L x u C T := by
  unfold splitTraceError
  ipra_enter [hv] with [hp,ht,tab,cover] using [Fermat.subst_prime,subst_splitIntegrals,
    subst_weightedSupport,subst_bounded,subst_embed,subst_subtract,subst_fixedTrace,subst_splitSum,
    subst_tupleDual]
  ipra_obtain ⟨first,second⟩ := e.allOpen.wk.impE hv
  have hh := Common.one_le_mul _ _ Common.one_le_two ht
  exact (bounded_abs_iff _ _ ht).iffMpr (near.join ht first (chartError.bound hp hh tab cover second))

theorem traceApproximation_of_weighted (hf : Γ ⊢[PRAAx] field q d)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B q a d L x)
    (cover : Γ ⊢[PRAAx] weightedSupport F G B K W q a d L x N y w)
    (central : Γ ⊢[PRAAx] centralUnits D (pieceModulus q a) d u)
    (e : Γ ⊢[PRAAx] sampleErrors F D G B K W q p d f l s X Y j r t a L x N y w u C
      (traceScale q p d f l s X Y j r t)) :
    Γ ⊢[PRAAx] traceApproximation F residueProgram
      (massEntries (unitDensity (signatureWeight D)) (splitTerms G B)) q p d f l s X Y j r t := by
  have hp := hf.andE₂.andE₂
  have ht := traceScale_pos (Γ := Γ) q p d f l s X Y j r t
  exact traceApproximation_of_mass hf (splitTerms_valid C hp hf.andE₂.andE₁ tab central)
    (splitTraceError.mass hf (sampleErrors.split hp ht tab cover e))

theorem traceApproximation_of_samples (hf : Γ ⊢[PRAAx] field q d)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B q a d L x)
    (cover : Γ ⊢[PRAAx] chartSupport F G B K q a d L x N y)
    (central : Γ ⊢[PRAAx] centralUnits D (pieceModulus q a) d u)
    (e : Γ ⊢[PRAAx] sampleErrors F D G B K W q p d f l s X Y j r t a L x N y w u C
      (traceScale q p d f l s X Y j r t)) :
    Γ ⊢[PRAAx] traceApproximation F residueProgram
      (massEntries (unitDensity (signatureWeight D)) (splitTerms G B)) q p d f l s X Y j r t :=
  traceApproximation_of_weighted hf tab (chartSupport.weighted W w cover) central e

#print axioms sampleErrors.split
#print axioms traceApproximation_of_weighted
#print axioms traceApproximation_of_samples

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
