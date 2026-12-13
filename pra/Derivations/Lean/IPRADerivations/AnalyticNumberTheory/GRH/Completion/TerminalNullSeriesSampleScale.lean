import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleRead

/-! Multiply all coefficients of a sampled polynomial by the
column inverse once, independently of the evaluation index. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFubini (row_entry)
open RationalArithmetic (subst_multiply)
open RationalSumLinearity (scaled_term sum_homogeneous)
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

theorem sample_scaled_at (c : PTm 1) (B : PTm 2) (j : PTm 1) :
    inst2 (multiply (Syn.shift c) B) j (var 0) = multiply c (inst2 B j (var 0)) := by
  simp only [inst2,subst_multiply,sample_read_shift]

theorem sample_scaled_row (g : Generated M x) (c : PTm 1) (B : PTm 2) (A : PTm 3) (i L : PTm 1) :
    (multiply (RationalFiniteFubini.row (TerminalJetChain.second B A) i L (var 0)) c ≐
      RationalFiniteFubini.row (TerminalJetChain.second (multiply (Syn.shift c) B) A) i L (var 0)) ∈ theory M x := by
  let u := pairT i (var 0)
  let F := GaussianRationalFubini.rowBody (TerminalJetChain.second B A)
  let K := TerminalJetChain.second (multiply (Syn.shift c) B) A
  have nil : Uses (theory M x) [] := by simp [Uses]
  have eq : (RationalFiniteFubini.row K i L (var 0) ≐ RationalSumLinearity.scaledSum F L c u) ∈ theory M x := by
    refine sample_sum_eq g _ _ _ _ _ ?_
    intro j _hj
    apply close (maximal M x) nil
    refine (row_entry K i j (var 0)).eqTrans (Prf.eqTrans ?_ (scaled_term F j c u).eqSymm)
    unfold K
    rw [TerminalJetChain.second_at,sample_scaled_at]
    refine (multiply_associative _ _ _).eqSymm.eqTrans
      ((multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans
        ((multiply_associative _ _ _).eqTrans ?_))
    refine multiply_congr (.eqRefl _) (Prf.eqTrans ?_ (row_entry (TerminalJetChain.second B A) i j (var 0)).eqSymm)
    rw [TerminalJetChain.second_at]
    exact .eqRefl _
  have ctx := prepend eq nil
  exact close (maximal M x) ctx (((item ctx 0).eqTrans
    ((sum_homogeneous F L c u).eqTrans (multiply_commutative _ _))).eqSymm)

#print axioms sample_scaled_at
#print axioms sample_scaled_row

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
