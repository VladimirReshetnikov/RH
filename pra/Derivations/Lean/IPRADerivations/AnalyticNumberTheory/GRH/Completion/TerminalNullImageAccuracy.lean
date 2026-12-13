import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteNetwork

/-! Deduce the full image coefficient test from shared directions and the accepted scalar comparisons. -/

set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open MinorSource (fixed weights context family width)
open MinorAxis (factors)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalJetChain (first)
open RationalFiniteFubini (column)
open MinorAxis (setup)
open MinorSource (shared sites targets)
open MinorSubst (slotImage volume)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem accuracy (g : Generated M x) (T Z Y G C m P b l c : PTm 1)
    (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (shape : setup T a.records a.Q ∈ theory M x)
    (common : shared T a.records Z a.Q Y G C m b ∈ theory M x)
    (live : ∀ v : PTm 1, lt v a.fullWords ∈ theory M x → a.fullFits v ∈ theory M x →
      weightAgreement a T Z P b l c v ∈ theory M x) (j : PTm 1) :
    let A := inputs (family T a.records a.Q)
    let S := sites T a.records a.Q
    let V := targets T a.records a.Q
    let r := width a.records a.Q
    let d := traceHeightSum V r r
    agreesAt a.p (succ P) (multiply (natCode c) (a.retainedCoefficient P b l A r d j))
      (fstT (exponentCoefficient (slotImage Y G C m a.Q b S V r) (degree a.Q b m d) j))
        ∈ theory M x := by
  intro A S V r d
  have ctx := prepend shape (prepend common (prepend (MinorSite.valid_in_model a g ok)
    (prepend (weight_column a g T Z P b l c d j hp live) (by simp [Uses] : Uses (theory M x) []))))
  apply close (maximal M x) ctx
  refine agree_congr (.eqRefl _) ?_ (item ctx 3)
  refine (network_column T a.records Z Y G C m a.Q b S V r j (item ctx 0) (item ctx 2) ?_).eqSymm
  exact MinorSource.all_samples T a.records Z a.Q Y G C m b
    (MinorSource.horizon T a.records a.Q (succ d) (degree a.Q b m d) j) (item ctx 0) (item ctx 1)

#print axioms accuracy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout
