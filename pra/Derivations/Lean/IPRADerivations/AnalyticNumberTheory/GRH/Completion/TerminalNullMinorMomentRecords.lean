import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentUnscale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMass

/-! For actual network records, the original block hypotheses give
a nonzero weighted column for every monomial with digits fitting a site.
The witness also retains the obstruction at the shifted precision. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_congr)
open Primes (prime)
open RationalPrimeValuation (nonzero)
open RationalFiniteFubini (column)
open TerminalJetChain (first)
open MinorLift (transform adjust adjust_mul)
open TerminalFillingKronecker (labelRange)
open TerminalFillingTraceLabelCounts (degreeCounts)
open HeckeColengthResidueUnitSearch (coordinateVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem radix_range (b e Q B : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hB : Γ ⊢[PRAAx] le b B) :
    Γ ⊢[PRAAx] labelRange (degreeCounts b e Q) Q B := by
  have localRange := degree_digit_range b Q e hb
  unfold labelRange
  ipra_enter [hs] with [hB]
  have h := localRange.allOpen.wk.impE hs
  simp only [Syn.shift,TerminalFillingTraceLabelCounts.subst_degreeCounts] at h
  exact lt_of_lt_of_le h hB

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem record_column (g : Generated M x) (X V G C m P k u b j : PTm 1) (E : PTm 2)
    (hp : prime a.p ∈ theory M x) (hk : le k a.N ∈ theory M x)
    (ok : a.valid (theory M x)) (blocks : Blend.blocks a V G C (theory M x))
    (hb : le one b ∈ theory M x) (hB : le b (pw a.p a.spacing) ∈ theory M x) :
    let T := MinorSource.records a.records X V G C m a.Q k
    let A := Blend.powers a.Q (Blend.side a) b E
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧
      nonzero (column (first (Blend.coefficients a T P k l (pw a.p u)) A) j
        (Blend.size a) (var 0)) ∈ theory M x ∧
      sDivisible a.p (u + succ (succ P)) (clearedColumn a T P k l (pw a.p u) b j E) ∉ theory M x := by
  intro T A
  have nil : Uses (theory M x) [] := by simp [Uses]
  have nz := Blend.mass_nonzero a g X V G C m k blocks
  have use := prepend hb (prepend hB nil)
  have h := close (maximal M x) use
    (radix_range b (inst2 E j (var 0)) a.Q _ (item use 0) (item use 1))
  obtain ⟨l,hl,live⟩ := column_survives a g T P k u b j E hp hk ok nz h
  have ne : neg (sDivisible a.p (u + succ (succ P))
    (clearedColumn a T P k l (pw a.p u) b j E)) ∈ theory M x := live
  have ctx := prepend hp (prepend nz (prepend h (prepend ne nil)))
  exact ⟨l,hl,close (maximal M x) ctx (unscale a T P k l (pw a.p u) b j _ E
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3)),live⟩

#print axioms radix_range
#print axioms record_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
