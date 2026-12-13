import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimeChecks

/-! Locate the primes requiring a relation by a positive signed debit or a divisor of an entry denominator in the unpowered corrected matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (ex_iff all_iff)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalCorrectedGram (Data)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open Primes (prime)
open TerminalIndexSplit (vectorNeeded vectorWitness subst_vectorWitness chargedAction subst_chargedAction)
open TerminalLatticeCyclic (vectorEquation subst_vectorEquation)
open TerminalIndexedMatrix (lift subst_lift)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open TerminalWeightedLocal (coefficients subst_coefficients)
open TerminalStandardBasis (simple subst_simple)
open TerminalIndexTable (table)
open TerminalEffectivePrice (due subst_due)
open RationalDeterminantPrimeIntegral (integralMatrix)
open TerminalNewtonPrefix (subst_zle)
open TerminalIndexEffective (request)
open TerminalRateAccount (row)
open TerminalContext (close Uses)
open TerminalModelGuard (maximal)
open TerminalGainPrice (at_variable)
open RationalDeterminantPrimeIntegral (integralRow integral subst_integralRow subst_integral)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalSupMetric (denominatorOf)
open TerminalLatticeSample (fixed cutoff localCheck)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

def pole (Ω : Set (Fm PTm 1)) (p A m : PTm 1) :=
  ∃ i j : PTm 1, lt i m ∈ Ω ∧ lt j m ∈ Ω ∧ dvd p (denominatorOf (cell A i j)) ∈ Ω

theorem integral_iff (gen : Generated M x) (p A m : PTm 1) :
    integralMatrix p A m ∈ theory M x ↔ ¬ pole (theory M x) p A m := by
  rw [integralMatrix,all_iff gen]
  have row_iff (i : PTm 1) : integralRow p A m i ∈ theory M x ↔
      ∀ j : PTm 1, lt j m ∈ theory M x → dvd p (denominatorOf (cell A i j)) ∉ theory M x := by
    rw [integralRow,all_iff gen]
    simp only [Fm.subst_imp,subst_lt,subst_integral,subst_cell,Syn.subst_var,
      Syn.subst_inst_shift,Syn.inst_zero]
    exact Iff.rfl
  simp only [Fm.subst_imp,subst_lt,subst_integralRow,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  constructor
  · rintro H ⟨i,j,hi,hj,d⟩
    exact (row_iff i).mp (H i hi) j hj d
  · intro h i hi
    exact (row_iff i).mpr fun j hj d => h ⟨i,j,hi,hj,d⟩

theorem positive_iff (e : ZT 1) :
    lt e.neg e.pos ∈ theory M x ↔ zle e (ZT.ofNat zero) ∉ theory M x := by
  have use : Uses (theory M x) [] := by simp [Uses]
  have cases := close (maximal M x) use (lt_or_le e.neg e.pos)
  constructor
  · intro pos h
    have u := TerminalRateAccount.prepend pos (TerminalRateAccount.prepend h use)
    have bot : Fm.bot ∈ theory M x := by
      refine close (maximal M x) u ?_
      have bound := TerminalRateAccount.item u 1
      change _ ⊢[PRAAx] le (e.pos+zero) (zero+e.neg) at bound
      exact lt_irrefl e.neg _ (lt_of_lt_of_le (TerminalRateAccount.item u 0)
        (le_congr (add_zero _) (zero_add _) bound))
    exact bot
  · intro h
    exact cases.resolve_right (fun b => h (close (maximal M x) (TerminalRateAccount.prepend b use)
      (le_congr (add_zero _).eqSymm (zero_add _).eqSymm Prf.hyp0)))

#print axioms integral_iff
#print axioms positive_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes
