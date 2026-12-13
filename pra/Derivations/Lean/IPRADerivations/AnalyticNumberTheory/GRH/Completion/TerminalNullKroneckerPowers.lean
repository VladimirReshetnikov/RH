import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomialPower

/-! For each exponent digit the full power fold stays below the
chosen degree. The statement applies to the actual matrix of directions
and to the raw matrix read from the whole network. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthResidueUnitSearch (coordinateVector)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem kronecker_power_lt (p J b F i L d : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hi : Γ ⊢[PRAAx] lt i L)
    (hd : Γ ⊢[PRAAx] lt d b) (hF : Γ ⊢[PRAAx] le (pw p J * pw b L) F) :
    Γ ⊢[PRAAx] lt (kroneckerWeight p J b i * d) F := by
  have hb := le_trans (Common.one_le_succ d) hd
  have step := Order.mul_lt_mul_left (pw_one_le hb i) hd
  have low := lt_of_lt_of_le (lt_congr (.eqRefl _) (pw_succ b i).eqSymm step) (pw_le_pw_exp hb hi)
  exact lt_of_lt_of_le (lt_congr (mul_assoc _ _ _).eqSymm (.eqRefl _)
    (Order.mul_lt_mul_left (pw_one_le hp J) low)) hF

theorem kronecker_power (p J b F S H X i L d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i L)
    (hd : Γ ⊢[PRAAx] lt d b) (hF : Γ ⊢[PRAAx] le (pw p J * pw b L) F)
    (hx : Γ ⊢[PRAAx] X ≐ coordinateVector F (kroneckerWeight p J b i)) :
    Γ ⊢[PRAAx] lt (kroneckerWeight p J b i * d) F ⋏
      (liftPower p F S H X d ≐ coordinateVector F (kroneckerWeight p J b i * d)) := by
  have low := kronecker_power_lt p J b F i L d (le_trans Common.one_le_two hp.andE₁) hi hd hF
  refine .andI low ?_
  ipra_rw [hx] using [subst_liftPower]
  exact lift_power_monomial p F S H _ d hp low

theorem kronecker_first_power (p J b F S H m N a k d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] lt a m) (hk : Γ ⊢[PRAAx] lt k N)
    (hd : Γ ⊢[PRAAx] lt d b) (hF : Γ ⊢[PRAAx] le (pw p J * pw b (directionStride m N)) F) :
    let i := pairT a k
    let X := cell (kroneckerRows p J b F m N zero) k a
    Γ ⊢[PRAAx] lt (kroneckerWeight p J b i * d) F ⋏
      (liftPower p F S H X d ≐ coordinateVector F (kroneckerWeight p J b i * d)) :=
  kronecker_power p J b F S H _ _ _ d hp (direction_pair_lt m N a k ha hk) hd hF
    (kronecker_first p J b F m N a k ha hk)

theorem kronecker_network_power (p J b F S H m N Q s a k d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] lt s Q)
    (ha : Γ ⊢[PRAAx] lt a m) (hk : Γ ⊢[PRAAx] lt k N)
    (hd : Γ ⊢[PRAAx] lt d b)
    (hF : Γ ⊢[PRAAx] le (pw p J * pw b (Q * directionStride m N)) F) :
    let i := directionLabel m N s a k
    let X := cell (entry (kroneckerNetwork p J b F m N Q) s) k a
    Γ ⊢[PRAAx] lt (kroneckerWeight p J b i * d) F ⋏
      (liftPower p F S H X d ≐ coordinateVector F (kroneckerWeight p J b i * d)) :=
  kronecker_power p J b F S H _ _ _ d hp (direction_label_lt m N Q s a k hs ha hk) hd hF
    (kronecker_network_at p J b F m N Q s a k hs ha hk)

#print axioms kronecker_power_lt
#print axioms kronecker_power
#print axioms kronecker_first_power
#print axioms kronecker_network_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
