import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleColumn

/-! The scalar read from an actual sampled network record is the
corresponding original cell times the fixed inverse fraction. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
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

theorem network_slot_scalar (g : Generated M x) (D I P L : PTm 1) (W : PTm 2)
    (N : PTm 1) (X : PTm 2) (c F J : PTm 1) (B : PTm 2) (m k r H T C : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (hf : labelRange F m a.r ∈ theory M x)
    (data : ∀ i : PTm 1, lt i L ∈ theory M x →
      a.networkSampleData (theory M x) D I P (inst2 W i (var 0)) N (inst2 X i (var 0))
        c F J (inst2 B i (var 0)) m k T C)
    (i s : PTm 1) (hi : lt i L ∈ theory M x) (hs : lt s (seriesCount a.p N J m (succ (H*N+k)) H) ∈ theory M x) :
    let R := succ (H*N+k)
    let G := a.gradeGrid D I F T m N
    let Z := a.pairingGrid P F T m N
    let V := a.networkSampleProgram D I P W N X c F J B m k r H T C
    let A := a.sampleGammas N X c F m
    let K := linearSamples a.p D I W N A J B m R k r H
    let S := seriesCount a.p N J m R H
    (inst3 (slotScalarMatrix V (Syn.shift S)) i s (var 0) ≐ multiply (inst3 K i s (var 0))
      (columnInverse a.p (pw a.p a.J) D I N J m R k H G Z C s)) ∈ theory M x := by
  intro R G Z V A K S
  obtain ⟨ha,he,hw,coords⟩ := a.network_sample_data D I P _ N _ c F J _ m k T C hp perm hf (data i hi)
  have nil : Uses (theory M x) [] := by simp [Uses]
  have bounds := close (maximal M x) nil (automatic_stride H N k)
  have e := (a.sample_ratio_result g D I _ N _ _ J _ m R k r H P _ _ _ _ s hp hD ha he hw bounds.2 coords hs).1
  unfold K A V networkSampleProgram
  rw [sample_slot_scalar_at,fixed_width,sample_program_at,linear_samples_at,sample_gammas_at,sample_quotients_at]
  have ctx := prepend hp (prepend hs (prepend e nil))
  apply close (maximal M x) ctx
  refine (RationalArithmetic.select_one _ _ _ (Totatives.sg_lt (item ctx 1))).eqTrans ?_
  exact record_scalar_ratio _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (item ctx 0) (item ctx 1) (item ctx 2)

#print axioms network_slot_scalar

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
