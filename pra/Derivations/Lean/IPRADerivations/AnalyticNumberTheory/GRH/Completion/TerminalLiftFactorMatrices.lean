import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGaussianConjugates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingClassCover
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingImaginary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLevelFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLevelGaussian

/-! # The two norm generators in the selected trace order

The first acts by the conjugate of the collision witness.
The second acts by x + yi for the computed two-square witnesses
of the additional prime and the binary factor's imaginary unit. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 65000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.FermatTwoSquares (Aw Bw)
open FinalLevelPlaceCount (fullCount)
open OrdinaryMovingTrace (atLevel trace_basis_at_level movingFactor moving_factor
  imaginaryMatrix imaginary_matrix imaginary_unit)
open Primes (prime)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalMetricGraph (TraceFactor)
open RationalNormRows (gaussian gaussianBar gaussian_pair gaussian_conjugates conjugatePair)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime)
open TerminalGainArchCofinal (level)
open TerminalRateSelected (certified)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (X t : PTm 1)

def principalFactor := movingFactor s.twist X (generator s X t)

def extraFactor (J : PTm 1) : TraceFactor 1 :=
  let i := imaginaryMatrix s.twist X
  let h := two*fullCount (num 18480) X
  let N := level s X t J
  ⟨atLevel s.twist X,gaussian i h (Aw N) (Bw N),gaussianBar i h (Aw N) (Bw N)⟩

def selectedMatrices (J : PTm 1) :=
  let T := atLevel s.twist X
  let h := two*fullCount (num 18480) X
  let p := firstLevelPrime s X t
  let q := secondLevelPrime s X t
  let N := level s X t J
  let M := principalFactor s X t
  let G := extraFactor s X t J
  prime p ⋏ prime q ⋏ lt p q ⋏ prime N ⋏
    RationalNormRows.pair M.action M.bar h (p*q) ⋏ RationalNormRows.pair G.action G.bar h N ⋏
    conjugatePair T.E T.a T.C h M.action M.bar ⋏ conjugatePair T.E T.a T.C h G.action G.bar

theorem selected_matrices (w J : PTm 1)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (res : Γ ⊢[PRAAx] rem s.twist (num 18480) ≐ num 9239)
    (cert : Γ ⊢[PRAAx] certified s X t w J) :
    Γ ⊢[PRAAx] selectedMatrices s X t J := by
  have f := selected_factors s X t w J res cert
  dsimp only at f
  ipra_rcases f as ⟨hp,hq,hlt,hn,norm⟩
  have a := moving_factor X res norm
  have b := imaginary_matrix s.twist X res
  have c := gaussian_pair b.andE₁ b.andE₂ (selected_squares s X t w J orig cert)
  have g := gaussian_conjugates (Aw (level s X t J)) (Bw (level s X t J))
    (trace_basis_at_level s.twist X res).andE₂.andE₁ (imaginary_unit s.twist X res)
  unfold selectedMatrices
  exact ipra_and [hp,hq,hlt,hn,a.andE₁,c,a.andE₂,g]

#print axioms selected_matrices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
