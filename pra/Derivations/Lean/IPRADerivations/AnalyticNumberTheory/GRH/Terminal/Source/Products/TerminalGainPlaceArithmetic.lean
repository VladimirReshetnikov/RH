import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeGain
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPrimePowerCharacter

/-! A literal source place summand is a dense arithmetic term at the
positive prime-power address, with both support guards. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPlaceArithmetic

open_ipra
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Analysis.Products (fact)
open TerminalOriginalPrimeGain (partnerAt partner selected gainRow zero_at_zero_exponent zero_at_far_power)
open TerminalLocalPrimeGain (row positivePart)
open PrimeRemainderPlaceWeights (placeWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def denseTerm (d Q places x N b Y τ j : PTm n) :=
  let W := placeWeight (selected places (partnerAt Q j τ)) x N b
  let H := fact N
  (monus one (inst2 quadP j d)+inst2 quadM j d)*monus (quo H j*Y) (H*W)

/-- This is the actual valuation row at every exponent, including
zero and the far boundary where the support masks apply. -/
theorem source_at (d p e Q places x N b Y τ : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (hY : Γ ⊢[PRAAx] le Y (x*b)) :
    let j := pw p e
    Γ ⊢[PRAAx] gainRow d p e Q places x N b Y τ ≐
      sg e*sg (monus N j)*denseTerm d Q places x N b Y τ j := by
  intro j
  refine .orE (zero_or_succ e) ?_ ?_
  · ipra_branch atZero
    exact (zero_at_zero_exponent d p e Q places x N b Y τ atZero).eqTrans
      (mul_eq_zero_of_left (mul_eq_zero_of_left ((Common.congrSg atZero).eqTrans sg_zero))).eqSymm
  · ipra_branch positive with [hd,odd,hp,hQ,hx,hN,hb,div,hY]
    refine .orE (lt_or_le j N) ?_ ?_
    · ipra_branch live with [hd,odd,hp,positive]
      have he := (Common.congrSg positive).eqTrans (sg_succ (pred e))
      have cut := Common.sg_of_one_le (Common.one_le_monus_of_lt j N live)
      have char := TerminalGainPrimePowerCharacter.coefficient d p e hd odd hp positive
      dsimp only [gainRow,partner,row,positivePart,denseTerm,j]
      ipra_rw [he,cut,char]
      ipra_ring
    · ipra_branch far with [hp,hQ,hx,hN,hb,div,hY]
      have cap := zero_at_far_power d p e Q places x N b Y τ hQ
        (le_trans Common.one_le_two hp.andE₁) hx hN hb div hY far
      exact cap.eqTrans (mul_eq_zero_of_left (mul_eq_zero_of_right
        ((Common.congrSg far).eqTrans sg_zero))).eqSymm

#print axioms source_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPlaceArithmetic
