import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.BezoutCombination
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussStackPair

/-! Fold the gcd of the modulus and the first t frequency
digits. Simultaneously update one packed probe by scaling
the preceding probe and adding the next cofactor row with
the two Bézout coefficients. Only a single word is stored,
regardless of the number of trace components. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborDiscriminantDual (coprime subst_coprime)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open PowerResidue (bC bS bT)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open SpreadNeighborAdjugate (adjugate subst_adjugate)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)
open SpreadNeighborIntegralResidue (holds subst_holds)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Cofactor

namespace Stack

namespace BezoutWord

def reduce : PTm 4 := gcd (var 1) (digit (var 2) (var 3) (var 0))

def content (q b t : PTm n) := ap3 (recDef (var 0) reduce) t q b

def primitive (q b f : PTm n) := content q b f ≐ one

ipra_subst content
ipra_subst primitive [subst_content]

theorem content_zero (q b : PTm n) : Γ ⊢[PRAAx] content q b zero ≐ q :=
  rec_zero_vecCons (var 0) reduce ![q,b]

theorem content_succ (q b t : PTm n) :
    Γ ⊢[PRAAx] content q b (succ t) ≐ gcd (content q b t) (digit q b t) := by
  have h := rec_succ_vecCons (Γ := Γ) (var 0) reduce t ![q,b]
  simp only [reduce,subst_gcd,subst_digit] at h
  simpa [content,ap3,reduce] using h

def advance (S d m q b i t v : PTm n) :=
  let a := content q b t
  let r := digit q b t
  vector q d one (vector q d (first q a r) zero v)
    (word S d q (factor q*second q a r) (t*m+i))

ipra_subst advance [subst_content,subst_digit,subst_vector,subst_first,subst_second,
  subst_word,subst_factor]

def update : PTm 8 :=
  advance (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 0) (var 1)

def folded (S d m q b i t : PTm n) :=
  ConciseIPRA.PTm.app (recDef zero update) ![t,S,d,m,q,b,i]

ipra_subst folded

theorem folded_zero (S d m q b i : PTm n) :
    Γ ⊢[PRAAx] folded S d m q b i zero ≐ zero := by
  simpa [folded] using rec_zero_vecCons (Γ := Γ) zero update ![S,d,m,q,b,i]

theorem folded_succ (S d m q b i t : PTm n) :
    Γ ⊢[PRAAx] folded S d m q b i (succ t) ≐
      advance S d m q b i t (folded S d m q b i t) := by
  simpa [folded,update,subst_advance] using
    rec_succ_vecCons (Γ := Γ) zero update t ![S,d,m,q,b,i]

theorem word_bound (S d m q b i t : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] lt (folded S d m q b i t) (pw q d) := by
  ipra_rcases zero_or_succ t as h | h with [hq]
  · ipra_rw [h,folded_zero] using [subst_folded]
    exact pw_one_le (le_trans Common.one_le_two hq) _
  · ipra_rw [h,folded_succ] using [subst_folded]
    exact vector_lt _ _ _ _ _ hq

#print axioms word_bound
#print axioms content_succ

end BezoutWord

end Stack

end Cofactor

#print axioms Cofactor.Stack.BezoutWord.folded_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
