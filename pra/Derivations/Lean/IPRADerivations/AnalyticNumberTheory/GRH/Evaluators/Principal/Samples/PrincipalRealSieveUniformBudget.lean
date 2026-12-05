import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealSievePrecision
import IPRADerivations.AnalyticNumberTheory.Sieve.Weights.SieveWeightFacts

/-! The two polynomial budgets on the full modulus pay every prime
stripping step at every smaller factor, on the same root clock. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealSieveUniformBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (positive_product)
variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- One full-modulus pair of inequalities settles the finite cost
at all divisors m·d simultaneously. -/
theorem factor (Q K a b m d t : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le one d) (ht : Γ ⊢[PRAAx] le one t)
    (fit : Γ ⊢[PRAAx] le (m*d) Q)
    (clock : Γ ⊢[PRAAx] le (num 512*pw Q (num 3)*((Q*t)*(Q*t))) (unit K))
    (weight : Γ ⊢[PRAAx] le (num 128*pw Q (num 4)*rootWeight K a b t) (unit K)) :
    let L := m*t
    let H := d*L
    let cost := phi m*monus b a*succ m*rootWeight K a b L+phi m*b*H*H+num 4*m*b*L
    Γ ⊢[PRAAx] le (num 32*m*m*cost) (b*unit K) := by
  intro L H cost
  let N := Q*t
  let w := rootWeight K a b t
  let r := rootWeight K a b L
  let c := monus b a
  have small : Γ ⊢[PRAAx] le m Q := le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left m hd)) fit
  have ph := le_trans (SieveWeightFacts.phi_le (Common.pos_of_one_le hm)) small
  have hN := positive_product Q t (le_trans hm small) ht
  have sq : Γ ⊢[PRAAx] le N (N*N) := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right N hN)
  have hHN : Γ ⊢[PRAAx] le H N := le_congr (by dsimp only [H,L]; ipra_ring) (.eqRefl _) (mul_le_mul_right t fit)
  have hLN : Γ ⊢[PRAAx] le L (N*N) := le_trans (mul_le_mul_right t small) sq
  have weightMono : Γ ⊢[PRAAx] le r w := rw_anti K a b (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right t hm))
  have su : Γ ⊢[PRAAx] le (succ m) (two*Q) := by ipra_le sl small+sl (le_trans hm small)
  have hc : Γ ⊢[PRAAx] le c b := Common.monus_le_self b a
  have q2 := Common.mul_le_mul small small
  have q3 := Common.mul_le_mul q2 ph
  have u := Common.mul_le_mul (Common.mul_le_mul (Common.mul_le_mul q3 hc) su) weightMono
  have z := Common.mul_le_mul (Common.mul_le_mul q3 (le_refl b)) (Common.mul_le_mul hHN hHN)
  have l := Common.mul_le_mul (Common.mul_le_mul (Common.mul_le_mul q2 small) (le_refl b)) hLN
  have c3 : Γ ⊢[PRAAx] pw Q (num 3) ≐ Q*Q*Q := (pw_succ Q two).eqTrans
    (congrMul (Common.pw_two Q) (.eqRefl Q))
  have c4 : Γ ⊢[PRAAx] pw Q (num 4) ≐ Q*Q*Q*Q := (pw_succ Q (num 3)).eqTrans
    (congrMul c3 (.eqRefl Q))
  have e3 := natEq c3
  have e4 := natEq c4
  apply mul_le_cancel_at (d := two) (Common.succ_pos _)
  ipra_le 64*sl u+64*sl z+256*sl l+𝔞 b*sl weight+𝔞 b*sl clock+
    192*𝔞 b*sl (zero_le (Q*Q*Q*(N*N))) using
    try dsimp only [L,H,N,w,r,c,cost] at *
    try ipra_simps
    rw [e3,e4]
    ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealSieveUniformBudget
