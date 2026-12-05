import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealFreshPrimeSieve
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Radical
import IPRADerivations.AnalyticNumberTheory.Sieve.Weights.SieveWeightFacts

/-! Quantitative prime stripping for the full signed real numerator.
At a new prime d, the numerator for qd is the difference between the q
numerators at H=dL and L, with the second scaled by the actual weight at
d. The common-denominator rounding error is uniform in the exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealSieveTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (phi_mul_at)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Radical (phi_prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one)
open GaussianCoefficientNameBounds (unit unit_positive)
open PrincipalRealAxisHead (mass)
variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- Positive boundary and positive mass limbs of the numerator after
multiplying the normalized pole-corrected real prefix by q b 2^K. -/
def boundary (q K a b H : PTm n) : PTm n := phi q*b*H*rootWeight K a b H
def weightedMass (q K a b H : PTm n) : PTm n := q*monus b a*mass q K a b H

/-- Both signs of the prime-stripping error, with a single explicit bound. -/
theorem signed (q K a b d L : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] prime d) (fresh : Γ ⊢[PRAAx] gcd d q ≐ one) (hL : Γ ⊢[PRAAx] le one L) :
    let H := d*L
    let Q := q*d
    let D := unit K
    let x := rootWeight K a b d
    let A := D*boundary Q K a b H+d*D*weightedMass q K a b H+d*x*boundary q K a b L
    let B := D*weightedMass Q K a b H+d*D*boundary q K a b H+d*x*weightedMass q K a b L
    let err := num 4*D*d*q*b*L
    Γ ⊢[PRAAx] le A (B+err) ⋏ le B (A+err) := by
  intro H Q D x A B err
  let c := monus b a
  let y := rootWeight K a b L
  let w := rootWeight K a b H
  have hd := le_trans Common.one_le_two hp.andE₁
  have phiQ := (phi_mul_at (Common.pos_of_one_le hq) (Common.pos_of_one_le hd)
    (gcd_comm_one (Common.pos_of_one_le hq) fresh)).eqTrans (congrMul (.eqRefl _) (phi_prime hp))
  have phiB := SieveWeightFacts.phi_le (Common.pos_of_one_le hq)
  have hc : Γ ⊢[PRAAx] le c b := Common.monus_le_self b a
  have eφ := natEq phiQ
  have ed := natEq (eq_add_of_le hd)
  have root := PrincipalRealRootProduct.product K a b d L hb hd hL
  have hD : Γ ⊢[PRAAx] le one D := unit_positive K
  have xD : Γ ⊢[PRAAx] le x D := rw_le K a b d
  have yD : Γ ⊢[PRAAx] le y D := rw_le K a b L
  have low : Γ ⊢[PRAAx] le (x*y) (D*w+D) := by ipra_le sl root.andE₁
  have high : Γ ⊢[PRAAx] le (D*w) (x*y+num 3*D) := by
    ipra_le sl root.andE₂+sl xD+sl yD+sl hD
  have sieve := PrincipalRealFreshPrimeSieve.aligned q K a b d L hb hq hp fresh
  refine .andI ?_ ?_
  · ipra_le 𝔞 d*𝔞 q*𝔞 c*sl sieve.andE₂+𝔞 d*𝔞 (phi q)*𝔞 b*𝔞 L*sl low+
      3*𝔞 D*𝔞 d*𝔞 q*𝔞 L*sl hc+𝔞 D*𝔞 d*𝔞 b*𝔞 L*sl phiB using
      try dsimp only [A,B,err,Q,H,c,x,y,w,D,boundary,weightedMass] at *
      try ipra_simps
      rw [eφ]
      linear_combination 𝔞 (unit K)*𝔞 (phi q)*𝔞 b*𝔞 d*𝔞 L*𝔞 (rootWeight K a b (d*L))*ed
  · ipra_le 𝔞 d*𝔞 q*𝔞 c*sl sieve.andE₁+𝔞 d*𝔞 (phi q)*𝔞 b*𝔞 L*sl high+
      𝔞 D*𝔞 d*𝔞 q*𝔞 L*sl hc+3*𝔞 D*𝔞 d*𝔞 b*𝔞 L*sl phiB using
      try dsimp only [A,B,err,Q,H,c,x,y,w,D,boundary,weightedMass] at *
      try ipra_simps
      rw [eφ]
      linear_combination -𝔞 (unit K)*𝔞 (phi q)*𝔞 b*𝔞 d*𝔞 L*𝔞 (rootWeight K a b (d*L))*ed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealSieveTransfer
