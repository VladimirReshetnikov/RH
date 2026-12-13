import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSamplePolynomial

/-! An unsupported cell admits the empty polynomial. Otherwise a
single nonzero sample certifies the inverse for the entire column. -/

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

theorem absent_polynomial (T u : PTm 1) (K : PTm 3) (s c : PTm 1) (V : PTm 2)
    (read : ∀ i : PTm 1, lt i (Blend.size a) ∈ theory M x →
      (powerScalar (entry (inst2 V i (var 0)) s) ≐ multiply (inst3 K i s (var 0)) c) ∈ theory M x)
    (absent : ¬ a.supportedCell (theory M x) K s) :
    Blend.polynomialColumn a T u V s (theory M x) := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  refine ⟨zero,zero,zero,zero,?_,?_⟩
  · intro i hi
    have obs : (inst3 K i s (var 0) ≐ scalarZero) ∈ theory M x := by
      by_contra nz
      exact absent ⟨i,hi,nz⟩
    have ctx := prepend (read i hi) (prepend obs nil)
    exact close (maximal M x) ctx ((item ctx 0).eqTrans
      ((multiply_congr (item ctx 1) (.eqRefl _)).eqTrans
        ((TerminalJetExponential.multiply_zero_left _).eqTrans
          (RationalGaussianRealPart.rational_sum_zero _ _).eqSymm)))
  intro j hj
  have ctx := prepend hj nil
  exact False.elim ((maximal M x).1 ctx (lt_zero_absurd _ (item ctx 0)))

theorem supported_polynomial (g : Generated M x) (T u : PTm 1) (K : PTm 3) (s b D : PTm 1) (V : PTm 2)
    (hp : prime a.p ∈ theory M x)
    (read : ∀ i : PTm 1, lt i (Blend.size a) ∈ theory M x →
      let v := entry (inst2 V i (var 0)) s
      (powerScalar v ≐ multiply (inst3 K i s (var 0)) (inverseFactor a.p (pw a.p a.J) D b)) ∈ theory M x ∧
      (inst3 K i s (var 0) ≐ powerTerm a.p (pw a.p a.J) D v) ∈ theory M x ∧ sharedOrEmpty v b ∈ theory M x)
    (raw : a.supportedCell (theory M x) K s →
      a.cellPolynomial (theory M x) T u K s (blendFactor a.p (pw a.p a.J) D b)) :
    Blend.polynomialColumn a T u V s (theory M x) := by
  let c := inverseFactor a.p (pw a.p a.J) D b
  by_cases live : a.supportedCell (theory M x) K s
  · refine a.live_polynomial g T u K s c _ V hp ?_ (fun i hi => (read i hi).1) (raw live)
    obtain ⟨i,hi,nz⟩ := live
    obtain ⟨_,e,h⟩ := read i hi
    have nil : Uses (theory M x) [] := by simp [Uses]
    have ctx := prepend hp (prepend h (prepend e (prepend nz nil)))
    exact close (maximal M x) ctx (live_inverse _ _ _ _ _ _
      (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3))
  exact a.absent_polynomial T u K s c V (fun i hi => (read i hi).1) live

#print axioms absent_polynomial
#print axioms supported_polynomial

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
