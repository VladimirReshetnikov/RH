import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimeMultiplicity

/-! Cancel the common long order in a strict weight comparison. On the direction side the source must be selected and its partner unselected, with the prime power times the near cutoff below the far cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPlaceWeights (placeWeight placeCutoff place_weight_bounds)
open TerminalOriginalPrimeGain (selected partner)
open Order (lt_of_mul_lt_mul_right mul_lt_mul_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cuts (a x N : PTm n) (hN : Γ ⊢[PRAAx] le x N) :
    Γ ⊢[PRAAx] le x (placeCutoff a x N) ⋏ le (placeCutoff a x N) N := by
  unfold placeCutoff
  ipra_cases (eq_or_ne a one) as [yes,no] with [hN]
  · ipra_rw [eqb_of_eq yes,monus_self]
    ipra_split! <;> ipra_le! with [hN]
  · ipra_rw [eqb_of_ne no,monus_zero]
    ipra_split! <;> ipra_le! with [hN]

theorem chain (j x N a b : PTm n) (hj : Γ ⊢[PRAAx] le one j) (hN : Γ ⊢[PRAAx] le x N)
    (ha : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one))
    (hb : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one))
    (h : Γ ⊢[PRAAx] lt (placeCutoff a x N*j) (placeCutoff b x N)) :
    Γ ⊢[PRAAx] a ≐ one ⋏ b ≐ zero ⋏ lt (x*j) N := by
  have gap := lt_of_le_of_lt
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hj)) h
  refine .andI ?_ (.andI ?_ (lt_of_le_of_lt (mul_le_mul_right j (cuts a x N hN).andE₁)
    (lt_of_lt_of_le h (cuts b x N hN).andE₂)))
  · ipra_cases ha as [off,yes] with [gap,hN]
    · have z : (a ≐ zero) :: Γ ⊢[PRAAx] placeCutoff a x N ≐ N := by
        unfold placeCutoff
        ipra_rw [off,eqb_zero_of_lt (le_refl one),monus_zero]
        ipra_ring
      exact lt_irrefl N _ (lt_of_lt_of_le (lt_congr z (.eqRefl _) gap) (cuts b x N hN).andE₂)
    · exact yes
  · ipra_cases hb as [off,yes] with [gap,hN]
    · exact off
    · have z : (b ≐ one) :: Γ ⊢[PRAAx] placeCutoff b x N ≐ x := by
        unfold placeCutoff
        ipra_rw [eqb_of_eq yes,monus_self]
        ipra_ring
      exact lt_irrefl x _ (lt_of_le_of_lt (cuts a x N hN).andE₁ (lt_congr (.eqRefl _) z gap))

theorem direction_cut (Q places x N b j τ ρ : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (hj : Γ ⊢[PRAAx] le one j)
    (h : Γ ⊢[PRAAx] lt (j*placeWeight (selected places ρ) x N b)
      (placeWeight (selected places τ) x N b)) :
    Γ ⊢[PRAAx] selected places τ ≐ one ⋏ selected places ρ ≐ zero ⋏ lt (x*j) N := by
  let a := selected places τ
  let c := selected places ρ
  have source := (place_weight_bounds a Q x N b hQ hx hN hb div).andE₂.andE₂.andE₂
  have target := (place_weight_bounds c Q x N b hQ hx hN hb div).andE₂.andE₂.andE₂
  have hc := le_trans hx (cuts a x N hN).andE₁
  refine chain j x N a c hj hN (Common.sg_zero_or_one _) (Common.sg_zero_or_one _) ?_
  exact lt_of_mul_lt_mul_right (lt_congr (mul_assoc _ _ _).eqSymm (source.eqTrans target.eqSymm)
    (mul_lt_mul_left hc h))

#print axioms cuts
#print axioms chain
#print axioms direction_cut

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes
