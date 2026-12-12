import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexPolynomialCofactor

/-! A polynomial certificate with scalar target p^j pays the selected
change on any lattice preserved by its cofactor. The spare exponent
rescales the integral coordinate map of the cofactor. -/

set_option autoImplicit false
set_option maxHeartbeats 195000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open Primes (prime)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalPolynomialGaussianEmbedding (coefficients)
open RationalPrimeValuation (ratio)
open TerminalCrossScalar (rows)
open TerminalIndexSplit (raw inside dilate slack enlarge_inside)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (lift compose refl assoc symm mul)
open TerminalLatticeMap (carries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stable (p F m A k d C e W w j c B U : PTm n) :=
  le j c ⋏ length W ≐ succ w ⋏
  equation (polynomial (rows F m) m) (raw A k d) (coefficients C (succ e)) W (ratio p j zero) ⋏
  carries p (action (rows F m) (residue F m C e) m) B B U m

theorem inside_of_stable (p F m A k d C e W w j c B U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] stable p F m A k d C e W w j c B U) :
    Γ ⊢[PRAAx] inside p (ratio p c zero) (action (rows F m) (TerminalCrossScalar.scalar F m A k d) m)
      B (dilate (slack p j c) U m) m := by
  let D := action (rows F m) (TerminalCrossScalar.scalar F m A k d) m
  let R := action (rows F m) (residue F m C e) m
  unfold stable at h
  ipra_rcases h as ⟨bound,len,eq,act⟩
  have e := cofactor_action F m A k d C e W w (ratio p j zero) hm len eq
  have a := compose (refl D m) (symm act.andE₂)
  have b := symm (assoc (Γ := Γ) D R (lift B m) m)
  have g := compose e (refl (lift B m) m)
  have t := TerminalIndexedMatrix.trans (TerminalIndexedMatrix.trans a b) g
  exact enlarge_inside p j c D B U m hp bound (.andI act.andE₁ t)

#print axioms inside_of_stable

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
