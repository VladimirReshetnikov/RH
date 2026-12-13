import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleMixed

/-! For mixed directions check the raw polynomial coefficient prices
by exponential order alone. Only supported linear cells need data, and
one supporting sample per cell suffices to identify its price. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
local notation "ν" => RationalPrimeValuation.value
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

def orderedCells (Ω : Set (Fm PTm 1)) (Y u D I : PTm 1) (W : PTm 2)
    (N : PTm 1) (X : PTm 2) (c F J : PTm 1) (B : PTm 2) (m k r H : PTm 1) : Prop :=
  let R := succ (H*N+k)
  let A := a.sampleGammas N X c F m
  let K := linearSamples a.p D I W N A J B m R k r H
  ∀ s : PTm 1, lt s (seriesCount a.p N J m R H) ∈ Ω →
    a.supportedCell Ω K s →
      a.orderPolynomial Ω Y u D I (quo s (seriesStride a.p N J m R H)) K s

theorem mixed_cell_polynomials (g : Generated M x) (Y u D I P : PTm 1) (W : PTm 2)
    (N : PTm 1) (X : PTm 2) (c F J : PTm 1) (B : PTm 2) (m k r H T : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (hf : labelRange F m a.r ∈ theory M x)
    (data : ∀ i : PTm 1, lt i (Blend.size a) ∈ theory M x →
      let Y := inst2 X i (var 0)
      integralVariables a.p N Y (a.Q*c) ∈ theory M x ∧ noConstants Y (a.Q*c) ∈ theory M x ∧
      coefficients a.p (inst2 B i (var 0)) m ∈ theory M x ∧
      coefficients a.p (inst2 W i (var 0)) (succ N) ∈ theory M x ∧
      ∀ b z : PTm 1, seriesSpot a.p N (a.networkGamma N Y c F m)
          (chosenExponents a.edges F m) J m k b z ∈ theory M x →
        indicesAdmissible a.Q a.N a.degree (tableItem T b z) ∈ theory M x ∧
        a.oneDirection P D I F b (tableItem T b z) ∈ theory M x)
    (raw : a.orderedCells (theory M x) Y u D I W N X c F J B m k r H) :
    let A := a.sampleGammas N X c F m
    let G := a.gradeGrid D I F T m N
    let Z := a.pairingGrid P F T m N
    a.cellPolynomials (theory M x) Y u D I W N A J B m k r H G Z (residualGrid a.p Z N m) := by
  intro A G Z s hs support
  let R := succ (H*N+k)
  let C := residualGrid a.p Z N m
  let K := linearSamples a.p D I W N A J B m R k r H
  refine a.order_polynomial Y u D I _ K s _ ?_ (raw s hs support)
  obtain ⟨i,hi,nz⟩ := support
  obtain ⟨hx,h0,hb,hw,slots⟩ := data i hi
  let X' := inst2 X i (var 0)
  let A' := a.networkGamma N X' c F m
  have row : a.networkSampleData (theory M x) D I P (inst2 W i (var 0)) N X'
      c F J (inst2 B i (var 0)) m k T C := by
    refine ⟨hx,h0,hb,hw,?_⟩
    intro b z spot
    obtain ⟨ad,budget⟩ := slots b z spot
    exact ⟨ad,a.residual_at P D I F T m N b z spot.1 spot.2.1 budget⟩
  obtain ⟨ha,he,_,_⟩ := a.network_sample_data D I P _ N _ c F J _ m k T C hp perm hf row
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hp nil
  have pos := close (maximal M x) ctx (pw_one_le (le_trans Common.one_le_two (item ctx 0).andE₁) a.J)
  have bounds := close (maximal M x) nil (automatic_stride H N k)
  rw [linear_samples_at,sample_gammas_at] at nz
  refine sample_charge_value g a.p (pw a.p a.J) D I (inst2 W i (var 0)) N A'
    (chosenExponents a.edges F m) J (inst2 B i (var 0)) m R k r H G Z C s hp pos hD ha he bounds.2 ?_ nz
  intro b z spot
  exact a.grid_charge P D I F T m N b z hp spot.1 spot.2.1 (slots b z spot).2

#print axioms mixed_cell_polynomials

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
