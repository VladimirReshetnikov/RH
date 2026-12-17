import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePowerColumns

/-! # Ramification of a power basis from two tests on its generator -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalBlockRank (regular_comm)
open RationalBlockTriangular (zeroMat)
open RationalCyclicAction (power orbitSum difference_integral)
open RationalIntegralBlocks (integerBasis_at integral_of_integer)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalRowSampling (ones)
open RationalStarAlgebraTraceForm (stdCol inRegAlg_id inRegAlg_sub)
open private succ_pred_of_lt from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct

namespace TraceOrder

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B : TraceOrder n} {p m s : PTm n}

/-- The relation on the stride-s generator and a power bound modulo p. -/
def cycleTests (A : TraceOrder n) (p s : PTm n) :=
  let U := entry A.E one
  let h := A.dim
  matEq (orbitSum (power U h s) h p) (zeroMat h h) h h ⋏
    bound p (power (RationalCyclicAction.difference U h) h (p*s)) h h (ZT.ofNat one)

theorem power_factor (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le one s)
    (size : Γ ⊢[PRAAx] p ≐ succ m) (dim : Γ ⊢[PRAAx] A.dim ≐ m*s)
    (hh : Γ ⊢[PRAAx] lt one A.dim) (a : Γ ⊢[PRAAx] A.valid)
    (unit : A.a = stdCol A.dim zero) (basis : Γ ⊢[PRAAx] powerBasis A.E A.dim)
    (tests : Γ ⊢[PRAAx] A.cycleTests p s) :
    let U := entry A.E one
    let h := A.dim
    Γ ⊢[PRAAx] A.ramifiedFactor p (orbitFactor U h s p)
      (RationalCyclicAction.difference U h) (ones h) (p*s) (pred h) zero := by
  intro U h
  have alg := a.andE₂.andE₁.andE₁
  have cols := generator_cyclic basis
  have ru := regular_entry alg.andE₁ hh
  have iu := integral_of_integer hp (integerBasis_at a.andE₂.andE₂.andE₁ hh)
  have rs := regular_complement s p alg.andE₁ ru
  have rt := inRegAlg_sub (inRegAlg_id _ _ _ alg.andE₁) ru
  have st : Γ ⊢[PRAAx] primeMultiple p (orbitFactor U h s p) (RationalCyclicAction.difference U h) h :=
    matEq_trans (regular_comm alg rs rt) (prime_complement tests.andE₁)
  have last := succ_pred_of_lt hh
  have hi : Γ ⊢[PRAAx] lt (pred h) h := le_congr (.eqRefl _) last.eqSymm (le_refl _)
  have top := factor_unit cols hs dim last size
  have low := orbit_projection hp iu cols st
  unfold collapse at low
  rw [← unit] at low
  exact .andI rs (.andI rt (.andI st (.andI (.andI (difference_integral _ _ _ hp iu) tests.andE₂)
    (.andI (integral_complement s hp iu) (.andI hi (.andI a.andE₁ (.andI top
      (.andI (integral_of_integer hp (integer_ones h)) low))))))))

theorem residues_of_cycle (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le one s)
    (size : Γ ⊢[PRAAx] p ≐ succ m) (dim : Γ ⊢[PRAAx] A.dim ≐ m*s)
    (hh : Γ ⊢[PRAAx] lt one A.dim) (a : Γ ⊢[PRAAx] A.valid) (b : Γ ⊢[PRAAx] B.valid)
    (unit : A.a = stdCol A.dim zero) (basis : Γ ⊢[PRAAx] powerBasis A.E A.dim)
    (ub : Γ ⊢[PRAAx] B.unitBound p) (red : Γ ⊢[PRAAx] reducedAt p B.E B.dim)
    (tests : Γ ⊢[PRAAx] A.cycleTests p s) : Γ ⊢[PRAAx] A.residues B p :=
  residues_of_factor hp a b unit ub red (power_factor hp hs size dim hh a unit basis tests)

#print axioms power_factor
#print axioms residues_of_cycle

end TraceOrder

end LeanProofs.IPRA.Analysis.RationalMetricGraph
