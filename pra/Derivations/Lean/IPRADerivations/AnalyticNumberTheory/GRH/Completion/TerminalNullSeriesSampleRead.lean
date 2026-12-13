import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleOriginal

/-! Relate a coded record, its original cell and its shared key at
each sampled index. This works before specializing to network directions. -/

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

theorem sample_program_scalar (g : Generated M x) (D I P L : PTm 1) (W : PTm 2)
    (N : PTm 1) (A : PTm 2) (E J : PTm 1) (B : PTm 2) (m k r H G Z C : PTm 1) (U : PTm 2)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (data : ∀ i : PTm 1, lt i L ∈ theory M x →
      a.sampleData (theory M x) D I (inst2 W i (var 0)) N (inst2 A i (var 0)) E J
        (inst2 B i (var 0)) m k P G Z C (inst2 U i (var 0)))
    (i s : PTm 1) (hi : lt i L ∈ theory M x) (hs : lt s (seriesCount a.p N J m (succ (H*N+k)) H) ∈ theory M x) :
    let R := succ (H*N+k)
    let V := sampleProgram a.p (pw a.p a.J) D I W N A J B m R k r H G Z C U
    let K := linearSamples a.p D I W N A J B m R k r H
    let b := sharedSlot a.p (pw a.p a.J) D I N J m R k H G Z C s
    let v := entry (inst2 V i (var 0)) s
    (powerScalar v ≐ multiply (inst3 K i s (var 0)) (inverseFactor a.p (pw a.p a.J) D b)) ∈ theory M x ∧
      (inst3 K i s (var 0) ≐ powerTerm a.p (pw a.p a.J) D v) ∈ theory M x ∧ sharedOrEmpty v b ∈ theory M x := by
  intro R V K b v
  obtain ⟨ha,he,hw,coords⟩ := data i hi
  have nil : Uses (theory M x) [] := by simp [Uses]
  have bounds := close (maximal M x) nil (automatic_stride H N k)
  have e := (a.sample_ratio_result g D I _ N _ E J _ m R k r H P G Z C _ s hp hD ha he hw bounds.2 coords hs).1
  unfold v V K
  rw [sample_program_at,linear_samples_at]
  have ctx := prepend hp (prepend hs (prepend e nil))
  refine ⟨close (maximal M x) ctx (record_scalar_ratio _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (item ctx 0) (item ctx 1) (item ctx 2)),e,?_⟩
  apply close (maximal M x) ctx
  have shared := sample_records_shared a.p (pw a.p a.J) D I (inst2 W i (var 0)) N (inst2 A i (var 0))
    J (inst2 B i (var 0)) m R k r H G Z C (inst2 U i (var 0)) s (item ctx 1)
  ipra_rw [shared_basis_at a.p (pw a.p a.J) D I N J m R k H G Z C s (item ctx 1)] at shared
    using [subst_sharedOrEmpty]
  exact shared

#print axioms sample_program_scalar

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
