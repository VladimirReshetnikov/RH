import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerLiftedForms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerParameterSlopes
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ExponentialWidth
import IPRADerivations.Algebra.FiniteSeries.SignedScalarUnits

/-! # Choosing the data for the Fourier comparison in a generated model

Use a monic sequence with two slots beyond the tower degree. The
constant term of the relation uses the indicated scalar unit. Its
inverse is computed in the same packet, at the precision of the jet. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generator_relation_lt)
open LeanProofs.IPRA.Foundations.BlockComplement (block_complement_div_mod)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Coefficients
open Primes (prime)
open MinorSubst (degreeWord volume)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalPrimeDivisibility (scalar_drop)
open ModularArithmetic (primePowerInverse prime_power_inverse)
open ExponentialScales (scales width_bounds)
open TerminalModelGuard (theory)

variable {M : PRAModel} {x : M.V} {v : FamilyNetwork 1} {d D I C c u b : PTm 1}

/-- The denominator bound already suffices in degree zero. The
construction of the tower is needed only in positive degree. -/
theorem comparison_of_positive (Gt : PTm 2)
    (hp : prime v.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (ints : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+quo d D))) (inst2 Gt j (var 0))) ∈ theory M x)
    (positive : le one d ∈ theory M x → comparison v (theory M x) b D d Gt) :
    comparison v (theory M x) b D d Gt := by
  refine ⟨?_, fun hd => (positive hd).2 hd⟩
  intro j hj
  have hi := ints j hj
  ipra_derive [hp,hD,hi]
  exact (scalar_drop _ _ _ _ hp (block_complement_div_mod D d hD).andE₁ hi).andE₁

/-- The width, sequence and size hypotheses of the tower, with D c
and I c as the two degrees and c as the Frobenius exponent. -/
theorem frame_dimensions (hp : prime v.p ∈ theory M x)
    (hs : scales v.p D I C ∈ theory M x) (cut : le I D ∈ theory M x) (hc : le two c ∈ theory M x) :
    let F := D*c
    let G := I*c
    let N := succ (succ F)
    le one I ∈ theory M x ∧ le I (pw v.p c) ∈ theory M x ∧
    le two G ∈ theory M x ∧ le two F ∈ theory M x ∧ lt c N ∈ theory M x := by
  intro F G N
  have hI : le one I ∈ theory M x := by
    ipra_derive [hp,hs,cut,hc]
    exact (width_bounds hp.andE₁ hs cut hc).andE₁
  have wide : le I (pw v.p c) ∈ theory M x := by
    ipra_derive [hp,hs,cut,hc]
    exact (width_bounds hp.andE₁ hs cut hc).andE₂
  have lower : le c G ∈ theory M x := by
    ipra_derive [hI]
    exact le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right c hI)
  have big : le c F ∈ theory M x := by
    ipra_derive [lower,cut]
    exact le_trans lower (mul_le_mul_right c cut)
  refine ⟨hI,wide,?_,?_,?_⟩
  · ipra_derive [hc,lower]
    exact le_trans hc lower
  · ipra_derive [hc,big]
    exact le_trans hc big
  · ipra_derive [big]
    exact Order.succ_le_succ (le_trans big (le_succ_self F))

theorem frame_inverse_pair (N : PTm 1)
    (hp : prime v.p ∈ theory M x) (hd : le one d ∈ theory M x)
    (hF : le two (D*c) ∈ theory M x) (hu : neg (dvd v.p u) ∈ theory M x) :
    let F := D*c
    let q := pw v.p (d+d)
    let U := towerScalarUnit v d F u
    let V := towerScalarUnit v d F (primePowerInverse v.p (d+d) u)
    let R := WordPacket.towerPacket v.p (d+d) c (polynomial v.p c) N D U
    (coeffMul q F R zero U V ≐ coeffUnit q F R zero) ∈ theory M x := by
  intro F q U V R
  ipra_derive [hp,hd,hF,hu]
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  exact monic_scalar_pair q F R zero _ _ hq (le_trans Common.one_le_two hF)
    (generator_relation_lt q F _ (le_trans Common.one_le_two hq))
    ((rem_of_eq (mul_comm _ _)).eqTrans (prime_power_inverse _ _ _ hp hk hu))

#print axioms comparison_of_positive
#print axioms frame_dimensions
#print axioms frame_inverse_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
