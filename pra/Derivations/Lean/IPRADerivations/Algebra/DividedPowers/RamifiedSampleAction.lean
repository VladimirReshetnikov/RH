import IPRADerivations.Algebra.DividedPowers.RamifiedPrecision
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower

/-! # A single quadratic action test for all sample lengths

Add a fixed number of rows at the input, and increase the
precision by the same amount. This makes the leading term
calculation available even when the requested degree is small.
The output uses the product form of the multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 15500

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt subst_weightedRoot)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open ModularArithmetic (primePowerInverse subst_primePowerInverse)
open Coefficients CoordinateCoefficients PackedMonicCoefficients
open MonicCoefficients (generatorPower subst_generatorPower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ramifiedPadding (p : PTm n) := p*p+p*p+p+p
ipra_subst ramifiedPadding

variable [Coefficients]

def quadraticActionTest (p d S a g : PTm n) :=
  let t := ramifiedPadding p
  let k := d+d+t
  let q := pw p k
  let R := weightedRoot q (pred q) p
  let Y := translatedCoordinate p k two R S (d+t) a
  jetRescale q two R S (succ (d+t)) (basis q two one) Y ≐ evalJet q two R S (d+t) (succ (d+t)) Y g

omit [Coefficients] in
ipra_subst quadraticActionTest [subst_ramifiedPadding,subst_weightedRoot,subst_translatedCoordinate,
  subst_jetRescale,subst_basis,subst_evalJet,pw]

def ramifiedParameter (p d S a b : PTm n) :=
  let k := d+d+ramifiedPadding p
  let q := pw p k
  let I := monus p one
  let D := I+I
  let j := primePowerInverse p k b
  let R := weightedRoot q p (pred q * (j*j))
  let P := coeffScale q D (pred q * b) (generatorPower q D R S I)
  let y := inst2 packedEvalBody a (packedEvalData q D R S P two)
  inst2 projectBody y (pairT (pw p (d+d)) D)

omit [Coefficients] in
ipra_subst ramifiedParameter [subst_ramifiedPadding,subst_primePowerInverse,subst_weightedRoot,
  subst_coeffScale,subst_generatorPower,subst_inst2,subst_packedEvalData,subst_pairT,pw]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

theorem ramified_sample_action (p d S₀ S a g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hd : Γ ⊢[PRAAx] le one d) (sym : Γ ⊢[PRAAx] quadraticActionTest p d S₀ a g) :
    let b := entry (entry g p) zero
    let Q := pw p (d+d)
    let I := monus p one
    let D := I+I
    let i := primePowerInverse p (d+d) b
    let R := weightedRoot Q p (pred Q * (i*i))
    let P := coeffMul Q D R S (generatorPower Q D R S I)
      (coeffScale Q D (pred Q) (coeffScalar Q D R S b))
    ∃ f : PTm n, Γ ⊢[PRAAx] neg (dvd p b) ⋏
      scalarCurveAction p (d+d) D I R S d (ramifiedParameter p d S a b) P b f := by
  intro b Q I D i R P
  let t := ramifiedPadding p
  let k := d+d+t
  have hI := PhiLower.two_le_odd_prime_sub_one hp odd
  have hIp : Γ ⊢[PRAAx] succ I ≐ p :=
    (congrSucc (PhiLower.monus_one_eq_pred p)).eqTrans
      (Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁)).eqSymm
  have hm := le_trans hd (le_add_right d d)
  have hdk : Γ ⊢[PRAAx] lt (d+t) k := by
    unfold k
    ipra_le! with [hd]
  obtain ⟨f,res⟩ := ramified_quadratic_action_at p k (d+d) I S S₀ S d t a g hp odd hI hIp hm
    (le_add_right _ _) hd (le_add_left t d) hdk sym
  have hQ := le_trans hp.andE₁ (le_base_pw hm)
  have hD := le_trans Common.one_le_two (le_trans hI (le_add_right I I))
  have hR := weighted_root_lt Q p D (pred Q * (i*i)) (le_trans Common.one_le_two hQ) hD
  have eq := ramified_product_form Q D R S I b hQ hD
    (coeff_power_unit Q D R S (basis Q D one) I hQ hD hR)
  exact ⟨f,.andI res.andE₁ (projected_curve_action_congr p (d+d) D I I R S zero zero d
    _ _ _ P b f (.eqRefl _) eq.eqSymm res.andE₂)⟩

#print axioms ramified_sample_action

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
