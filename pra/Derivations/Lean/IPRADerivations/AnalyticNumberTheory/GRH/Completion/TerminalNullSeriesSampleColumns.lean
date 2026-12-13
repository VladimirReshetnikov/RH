import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentNetwork

/-! To construct a network readout it suffices to expand the original
linear cells that are nonzero at some sample. There are no polynomial
or valuation hypotheses on the masked or divided records. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPrimeValuation (nonzero)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalArithmetic (multiply)
open TerminalJetExponential (coefficients)
open TerminalFillingKronecker (labelRange)
open GaussianRationalFubini (column_entry)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalDeterminantPrimeIntegral (integral integral_multiply)
open Primes (prime)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def cellPolynomials (Ω : Set (Fm PTm 1)) (T u D I : PTm 1) (W : PTm 2)
    (N : PTm 1) (A : PTm 2) (J : PTm 1) (B : PTm 2) (m k r H G Z C : PTm 1) : Prop :=
  let R := succ (H*N+k)
  let K := linearSamples a.p D I W N A J B m R k r H
  let V := pw a.p a.J
  ∀ s : PTm 1, lt s (seriesCount a.p N J m R H) ∈ Ω →
    a.supportedCell Ω K s → a.cellPolynomial Ω T u K s
      (blendFactor a.p V D (sharedSlot a.p V D I N J m R k H G Z C s))

theorem sample_polynomials (g : Generated M x) (T D I P u : PTm 1) (W : PTm 2)
    (N : PTm 1) (A : PTm 2) (E J : PTm 1) (B : PTm 2) (m k r H G Z C : PTm 1) (U : PTm 2)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (data : ∀ i : PTm 1, lt i (Blend.size a) ∈ theory M x →
      a.sampleData (theory M x) D I (inst2 W i (var 0)) N (inst2 A i (var 0)) E J
        (inst2 B i (var 0)) m k P G Z C (inst2 U i (var 0)))
    (raw : a.cellPolynomials (theory M x) T u D I W N A J B m k r H G Z C) :
    let R := succ (H*N+k)
    let V := sampleProgram a.p (pw a.p a.J) D I W N A J B m R k r H G Z C U
    Blend.polynomialSamples a T u V (seriesCount a.p N J m R H) (theory M x) := by
  intro R V s hs
  let K := linearSamples a.p D I W N A J B m R k r H
  let b := sharedSlot a.p (pw a.p a.J) D I N J m R k H G Z C s
  refine a.supported_polynomial g T u K s b D V hp ?_ (raw s hs)
  intro i hi
  exact a.sample_program_scalar g D I P (Blend.size a) W N A E J B m k r H G Z C U hp hD data i s hi hs

theorem readout_from_cells (g : Generated M x) (T D I P u : PTm 1) (W : PTm 2)
    (N : PTm 1) (A : PTm 2) (E J : PTm 1) (B : PTm 2) (m k r H G Z C : PTm 1) (U : PTm 2)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (data : ∀ i : PTm 1, lt i (Blend.size a) ∈ theory M x →
      a.sampleData (theory M x) D I (inst2 W i (var 0)) N (inst2 A i (var 0)) E J
        (inst2 B i (var 0)) m k P G Z C (inst2 U i (var 0)))
    (raw : a.cellPolynomials (theory M x) T u D I W N A J B m k r H G Z C)
    (Y : PTm 2) (eq : ∀ i : PTm 1, lt i (Blend.size a) ∈ theory M x →
      (inst2 Y i (var 0) ≐ inst2 (sampleSeries a.p D I W N A J B m k r H) i (var 0)) ∈ theory M x) :
    Blend.networkReadout a T D I P u Y (theory M x) :=
  ⟨W,N,A,E,J,B,m,k,r,H,G,Z,C,U,fun i hi => ⟨eq i hi,data i hi⟩,
    a.sample_polynomials g T D I P u W N A E J B m k r H G Z C U hp hD data raw⟩

#print axioms sample_polynomials
#print axioms readout_from_cells

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
