import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleWitness

/-! Combine uniform sample tables after erasing empty slots. Only
combined scalar sums must be integral. A source delivers every replay. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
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

def sharedIntegral (Ω : Set (Fm PTm 1)) (p : PTm 1) (W V : PTm 2) (L H : PTm 1) : Prop :=
  let f := sampleMatrix W V (Syn.shift H)
  ∀ s : PTm 1, lt s H ∈ Ω → neg (columnScalar f L (var 0) s ≐ scalarZero) ∈ Ω →
    integral p (columnScalar f L (var 0) s) ∈ Ω

theorem shared_powered (g : Generated M x) (D I P : PTm 1) (W Y V : PTm 2) (L H B : PTm 1)
    (hp : prime a.p ∈ theory M x)
    (data : ∀ i : PTm 1, lt i L ∈ theory M x →
      (inst2 Y i (var 0) ≐ powerSum a.p (pw a.p a.J) D (inst2 V i (var 0)) H) ∈ theory M x ∧
      ∀ s : PTm 1, lt s H ∈ theory M x →
        a.replaySlots D I (theory M x) P (entry (inst2 V i (var 0)) s))
    (same : sharedSamples (theory M x) V L H B)
    (check : sharedIntegral (theory M x) a.p W V L H) :
    a.poweredCoefficient D I (theory M x) P (RationalFiniteSum.sum (blendBody W Y) L (var 0)) := by
  let f := sampleMatrix W V (Syn.shift H)
  let R := pw a.p a.J
  have live : a.templateReady D I P (theory M x) f B L H (var 0) := by
    intro s hs nz
    obtain ⟨i,hi,key⟩ := shared_witness g W V L H B s same hs nz
    have ctx := prepend key (by simp [Uses] : Uses (theory M x) [])
    exact ⟨check s hs nz,a.replay_reweight D I P _ _ scalarZero
      (close (maximal M x) ctx (item ctx 0).eqSymm) ((data i hi).2 s hs)⟩
  refine ⟨templateTable f B L H (var 0),H,a.template_rows _ _ _ _ _ _ _ _ hp live,?_⟩
  have nil : Uses (theory M x) [] := by simp [Uses]
  have eq := shared_matrix g W V a.p R D L H B same
  have total := flat_sum g W Y V (Syn.shift H) a.p R D L H (var 0) (by
    intro i hi
    rw [fixed_width]
    exact ⟨close (maximal M x) nil (le_refl _),(data i hi).1⟩)
  have ctx := prepend total (prepend eq nil)
  exact close (maximal M x) ctx ((item ctx 0).eqTrans
    (template_sum f a.p R D L H (var 0) B (item ctx 1)))

#print axioms shared_powered

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
