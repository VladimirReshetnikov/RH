import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentCancel

/-! A nonzero coefficient residue at any packed exponent forces a
nonzero linear combination of the actual adjusted monomial columns. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem weighted_detection (g : Generated M x) (T P k u X i : PTm 1)
    (hp : prime a.p ∈ theory M x) (hk : le k a.N ∈ theory M x)
    (ok : a.valid (theory M x)) (nz : nonzero (Blend.mass a T) ∈ theory M x)
    (hi : lt i (codeCount a) ∈ theory M x)
    (live : (rem (entry X i) (pw a.p (succ (succ P))) ≐ zero) ∉ theory M x) :
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧
      nonzero (weighted a T P k l (pw a.p u) X) ∈ theory M x ∧
      sDivisible a.p (u + succ (succ P))
        (multiply (Blend.mass a T) (weighted a T P k l (pw a.p u) X)) ∉ theory M x := by
  obtain ⟨l,hl,hit⟩ := detect_combination a g (succ P) k X i hp hk ok hi live
  have ne : neg (sDivisible a.p (succ (succ P)) (response a (succ P) k l X)) ∈ theory M x := hit
  have ctx := prepend hp (prepend (normalize_combination a g T P k l (pw a.p u) X hp nz)
    (prepend (response_value a g (succ P) k l X hp) (prepend ne
      (by simp [Uses] : Uses (theory M x) []))))
  have pair := close (maximal M x) ctx (unscale_sum a.p u (succ (succ P))
    (weighted a T P k l (pw a.p u) X) (Blend.mass a T)
    (response a (succ P) k l X) (transformed a (succ P) k l X)
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3))
  exact ⟨l,hl,pair.1,pair.2⟩

#print axioms weighted_detection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
