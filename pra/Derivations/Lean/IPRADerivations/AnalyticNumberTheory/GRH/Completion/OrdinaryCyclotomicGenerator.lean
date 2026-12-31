import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclicData
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBasePeriod
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryConductor

/-! # The cyclotomic generator of the ordinary tensor basis

Take the binary, ternary, 5, 7 and 11 factors in the same order as in
the extension by the quadratic algebra. Their product generator gives
the change of basis from ascending powers at the full conductor. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceExtension

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul_right coprime_pow_left coprime_pow_right)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open CyclotomicPowerColumn (baseTransport base_transport_of_generators)
open RationalMetricGraph.TraceOrder (CyclicData binary cyclotomic)
open RationalMetricGraph.TraceOrder.CyclicData (ofPower split_binary split_odd split_prime)
open PrimeNumerals (p2 p3 p5 p7 p11 coprime_of_lt)
open SpreadNeighborOrdinaryConductor (conductor odd conductor_totient)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q : PTm n}

def cyclicData (a b : PTm n) : CyclicData n :=
  (ofPower (binary a) (pw two (succ (succ a)))).tensor
    ((ofPower (cyclotomic (num 3) two (pw (num 3) b)) (pw (num 3) (succ b))).tensor
      ((ofPower (cyclotomic (num 5) (num 4) one) (num 5)).tensor
        ((ofPower (cyclotomic (num 7) (num 6) one) (num 7)).tensor
          (ofPower (cyclotomic (num 11) (num 10) one) (num 11)))))

theorem cyclic_conductor (a b : PTm n) : (cyclicData a b).conductor = conductor (succ a) b := rfl

theorem cyclic_split (a b : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    CyclicData.Split Γ q (cyclicData a b) := by
  have cop {r : ℕ} (h : Γ ⊢[PRAAx] prime (num r : PTm n)) (hr : r < 5) :
      Γ ⊢[PRAAx] gcd (num r : PTm n) odd ≐ one :=
    coprime_mul_right (coprime_of_lt h p5 hr) (coprime_mul_right
      (coprime_of_lt h p7 (by omega)) (coprime_of_lt h p11 (by omega)))
  have g11 := split_prime hq p11 (num_le (a := 2) (b := 10) (by decide)) (.eqRefl _)
  have g7 := split_prime hq p7 (num_le (a := 2) (b := 6) (by decide)) (.eqRefl _)
  have g5 := split_prime hq p5 (num_le (a := 2) (b := 4) (by decide)) (.eqRefl _)
  have g3 := split_odd hq p3 (le_refl two) (.eqRefl _) (.eqRefl (pw (num 3) b))
    (pw_succ (num 3) b).eqSymm
  have t7 := g7.tensor g11 hq (coprime_of_lt p7 p11 (by decide))
  have t5 := g5.tensor t7 hq (coprime_mul_right (coprime_of_lt p5 p7 (by decide))
    (coprime_of_lt p5 p11 (by decide)))
  have t3 := g3.tensor t5 hq (coprime_pow_left (cop p3 (by decide)) (succ b))
  exact (split_binary a hq p2).tensor t3 hq (coprime_pow_left
    (coprime_mul_right (coprime_pow_right (coprime_of_lt p2 p3 (by decide)) (succ b))
      (cop p2 (by decide))) (succ (succ a)))

theorem cyclic_degree (a b : PTm n) :
    Γ ⊢[PRAAx] (cyclicData a b).order.dim ≐ phi (conductor (succ a) b) :=
  (cyclic_split a b p2).degree

theorem cyclic_degree_gt_one (a b : PTm n) :
    Γ ⊢[PRAAx] lt one (phi (conductor (succ a) b)) := by
  have low := Common.mul_le_mul (Γ := Γ) (pw_one_le Common.one_le_two (succ a))
    (Common.mul_le_mul (pw_one_le (num_le (a := 1) (b := 3) (by decide)) b)
      (num_le (a := 2) (b := 480) (by decide)))
  exact le_congr (by ipra_ring) (conductor_totient (succ a) b).eqSymm low

theorem cyclic_transport (a b : PTm n) :
    let G := (cyclicData a b).generator
    Γ ⊢[PRAAx] baseTransport (conductor (succ a) b) G.T G.X :=
  base_transport_of_generators (A := (cyclicData a b).order) (G := (cyclicData a b).generator)
    (cyclic_split a b p2).positive (cyclic_degree_gt_one a b) (cyclic_degree a b)
    (fun _ hq => (cyclic_split a b hq).generator)

#print axioms cyclic_conductor
#print axioms cyclic_split
#print axioms cyclic_degree
#print axioms cyclic_degree_gt_one
#print axioms cyclic_transport

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceExtension
