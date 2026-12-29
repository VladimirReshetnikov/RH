import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearCandidate
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearFlagTest
import IPRADerivations.Foundations.BoundedSyntaxSearch

/-! # A deterministic common frame for local projector tests

Search the bounded list in numerical order. If two projectors have
one strong plane in common, their lists of successful indices agree.
A witness for one search then suffices to identify both outputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 29300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula leastAt leastAt_le leastAt_hit)
open LeanProofs.IPRA.Foundations.BoundedReflection (wit)
open RationalMatrixAlgebra (integralRect matMul identityMat)
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation (bound modAt)
open RationalSignedInteger (natCode)
open RationalSlicedFrame (strongPlane formula_strongPlaneB)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e k m A A' z b r B C D U : PTm n}

ipra_bounded shearCandidate (p e k A m z) as candidateB formula_candidateB
  using [formula_strongPlaneB]

private def candidateTest : BFm 6 :=
  candidateB (var 1) (var 2) (var 3) (var 4) (var 5) (var 0)

def shearChoice (p e k A m : PTm n) :=
  leastAt candidateTest (shearCandidateSize p e k m) ![p,e,k,A,m]

theorem subst_shearChoice {s : ℕ} (σ : Fin n → PTm s) (p e k A m : PTm n) :
    Syn.subst σ (shearChoice p e k A m) =
      shearChoice (Syn.subst σ p) (Syn.subst σ e) (Syn.subst σ k) (Syn.subst σ A) (Syn.subst σ m) := by
  simp only [shearChoice,leastAt,wit,Search.mu,subst_ap2,LeanProofs.IPRA.Foundations.BoundedSyntax.subst_pack,subst_shearCandidateSize]
  congr 2
  funext i
  fin_cases i <;> rfl

private theorem candidate_at (p e k A m z : PTm n) :
    (formula candidateTest).subst (Fin.cons z ![p,e,k,A,m]) = shearCandidate p e k A m z := by
  rw [candidateTest,formula_candidateB,subst_shearCandidate]
  rfl

theorem shearChoice_le (h : Γ ⊢[PRAAx] shearCandidate p e k A m z) :
    Γ ⊢[PRAAx] le (shearChoice p e k A m) z := by
  rw [← candidate_at] at h
  exact leastAt_le candidateTest _ ![p,e,k,A,m] h

theorem shearChoice_hit (h : Γ ⊢[PRAAx] lt (shearChoice p e k A m) (shearCandidateSize p e k m)) :
    Γ ⊢[PRAAx] shearCandidate p e k A m (shearChoice p e k A m) := by
  rw [← candidate_at]
  exact leastAt_hit candidateTest _ ![p,e,k,A,m] h

theorem shearChoice_exists (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m)
    (sq : let D := e+(e+(e+k))
      Γ ⊢[PRAAx] modAt p (D+D) (matMul A A m m m) (scaleMat (natCode (pw p e)) A m m) m m)
    (pos : Γ ⊢[PRAAx] neg (bound p A m m (ZT.ofNat (e+(e+(e+k))))))
    (proper : Γ ⊢[PRAAx] neg (modAt p (e+(e+(e+k))) A
      (scaleMat (natCode (pw p e)) (identityMat m) m m) m m)) :
    Γ ⊢[PRAAx] lt (shearChoice p e k A m) (shearCandidateSize p e k m) := by
  have h := shearCandidate_localPack hp ia sq pos proper
  exact lt_of_le_of_lt (shearChoice_le h.andE₂) h.andE₁

theorem shearChoice_eq (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ia' : Γ ⊢[PRAAx] integralRect p A' m m)
    (f : Γ ⊢[PRAAx] strongPlane p e k A m b r B C D U)
    (f' : Γ ⊢[PRAAx] strongPlane p e k A' m b r B C D U)
    (ok : Γ ⊢[PRAAx] lt (shearChoice p e k A m) (shearCandidateSize p e k m)) :
    Γ ⊢[PRAAx] shearChoice p e k A m ≐ shearChoice p e k A' m := by
  have right := shearChoice_le ((shearCandidate_same _ hp ia ia' f f').iffMp (shearChoice_hit ok))
  have h := shearChoice_hit (lt_of_le_of_lt right ok)
  exact le_antisymm (shearChoice_le ((shearCandidate_same _ hp ia ia' f f').iffMpr h)) right

#print axioms formula_candidateB

#print axioms subst_shearChoice
#print axioms shearChoice_le
#print axioms shearChoice_hit
#print axioms shearChoice_exists
#print axioms shearChoice_eq

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
