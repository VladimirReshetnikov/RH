import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalScalarRowReading
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformGraph
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaRatios
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexGammaTests

/-! # Reading the volume factor of both selected blocks

The coefficient list stores the ratio of a constant polynomial and
one. Its normalized value in the fixed data is the prescribed product
of powers at every argument, independently of the appended basis. -/

set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (append)
open GaussianRationalHorner (subst_evaluate)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalMonicConstant (constant subst_constant)
open RationalMonicQuotient (quotient subst_quotient)
open RationalMonicScalarRemainderSpecialization (subst_scalarRows)
open RationalPolynomialDiagonal (amount subst_amount)
open RationalScalarRows (rows subst_rows read_constant_by_one)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalLatticeCyclic (normalized subst_normalized)
open TerminalLatticeSample (fixed ratioData ratioList subst_polynomial)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem uniform_of_read (a : TerminalCorrectedGram.Data n) (X Y k F : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (read : Γ ⊢[PRAAx] a.volume ≐ normalized (quotient (rows F a.degree)
      (constant (amount X Y k) a.degree) (constant scalarOne a.degree) a.degree) a.degree) :
    Γ ⊢[PRAAx] uniformVolume a X Y k := by
  unfold uniformVolume TerminalCorrectedGram.Data.Z
  ipra_enter with [hm,read] using [subst_rows,subst_scalarRows,subst_normalized,subst_quotient,
    subst_constant,subst_amount,subst_scalarOne]
  ipra_rw [read] using [subst_rows,subst_scalarRows,subst_evaluate]
  exact read_constant_by_one _ _ _ hm

theorem uniform_readback (a : TerminalTraceGram.Data 1) (L A B X Y r tail o : PTm 1) (x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x)) :
    let cut := ratioList a L A B (constant (amount X Y r) a.degree) (BasisExponents.unitBottom a)
    let b := (ratioData a L).withBasis r o
    Γ ⊢[PRAAx] uniformVolume (atInput (fixed b (append cut tail) r) x)
      (scalarAt X x) (scalarAt Y x) (scalarAt r x) := by
  intro cut b
  refine uniform_of_read _ _ _ _ (scalarAt (normalized a.generator a.degree) x) hm ?_
  have h := (ThetaCosts.factor_addresses (Γ := Γ) a L A B
    (constant (amount X Y r) a.degree) (BasisExponents.unitBottom a) tail x).andE₂
  simp only [ThetaCosts.factor,BasisExponents.unitBottom,scalarAt,subst_constant,subst_amount,
    subst_scalarOne,subst_normalized] at h
  simp only [atInput,fixed,b,TerminalTraceGram.Data.withBasis,cut,scalarAt,subst_normalized,subst_polynomial]
  ipra_rw [h] using [subst_normalized]

#print axioms uniform_of_read
#print axioms uniform_readback

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
