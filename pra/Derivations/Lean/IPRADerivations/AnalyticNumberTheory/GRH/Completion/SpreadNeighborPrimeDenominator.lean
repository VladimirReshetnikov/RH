import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDiscriminantBound

/-! A coarse p-power denominator for the inverse suffices. Its
exponent may depend on the rank. Coprimality removes the factor
Δ from the bound deduced from the adjoint of the forward map. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPrimeDenominator

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open SpreadMatrixTrace (same subst_same)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborTraceScale (scaled subst_scaled)
open SpreadNeighborIntegral (integral subst_integral subst_integer)
open SpreadNeighborIntegralBasis (Basis)
open SpreadNeighborTraceProducts (agrees subst_agrees)
open SpreadNeighborClearing (subst_clear)
open SpreadNeighborDiscriminantDual (dual subst_dual coprime subst_coprime)
open SpreadNeighborDiscriminantBound (multiple)
open SpreadNeighborCoprimeClearing (reduce powers)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {B : Basis} {A N S T U D Δ X G i f y p P k : PTm n}

theorem sharpen (hd : Γ ⊢[PRAAx] le one D) (hp : Γ ⊢[PRAAx] le two P)
    (hc : Γ ⊢[PRAAx] coprime Δ P)
    (v : Γ ⊢[PRAAx] agrees B T N D i f y) (hx : Γ ⊢[PRAAx] integral X N)
    (a : Γ ⊢[PRAAx] identityCells (rightMap X G N N N) N)
    (h : Γ ⊢[PRAAx] same (pull T X N) U N N)
    (g : Γ ⊢[PRAAx] scaled U S (signed D zero) N)
    (b : Γ ⊢[PRAAx] dual A S Δ N) (l : Γ ⊢[PRAAx] SpreadNeighborRowTests.scaled G N P) :
    Γ ⊢[PRAAx] SpreadNeighborRowTests.scaled G N D := by
  ipra_enter [ht,hj] with [hd,hp,hc,v,hx,a,h,g,b,l] using [subst_coprime,subst_agrees,
    subst_integral,subst_identityCells,subst_rightMap,subst_same,subst_pull,subst_scaled,subst_signed,
    subst_dual,SpreadNeighborRowTests.subst_scaled,subst_integer,subst_clear,subst_cell]
  exact reduce _ _ hp hc (multiple hd v hx a h g b ht hj) (SpreadNeighborRowTests.entry l ht hj)

theorem at_prime (hp : Γ ⊢[PRAAx] Primes.prime p)
    (good : Γ ⊢[PRAAx] neg (rem Δ p ≐ zero))
    (v : Γ ⊢[PRAAx] agrees B T N (p*p) i f y) (hx : Γ ⊢[PRAAx] integral X N)
    (a : Γ ⊢[PRAAx] identityCells (rightMap X G N N N) N)
    (h : Γ ⊢[PRAAx] same (pull T X N) U N N)
    (g : Γ ⊢[PRAAx] scaled U S (signed (p*p) zero) N)
    (b : Γ ⊢[PRAAx] dual A S Δ N)
    (l : Γ ⊢[PRAAx] SpreadNeighborRowTests.scaled G N (pw p (succ k))) :
    Γ ⊢[PRAAx] SpreadNeighborRowTests.scaled G N (p*p) := by
  have d := powers k hp good
  exact sharpen (le_trans Common.one_le_two (SpreadNeighborNormalize.two_square hp.andE₁))
    d.andE₁ d.andE₂ v hx a h g b l

#print axioms at_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPrimeDenominator
