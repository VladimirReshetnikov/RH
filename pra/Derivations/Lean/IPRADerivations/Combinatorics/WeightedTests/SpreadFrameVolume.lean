import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameProduct
import IPRADerivations.Combinatorics.WeightedTests.SpreadReverseMass

/-! # A common bound for a product of frame factors

The extra exponent covers a weight at each place and rank as well
as the cost of replacing every varying exponent by f k. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadBesselFactorials (series subst_series)
open SpreadLinkRatio (wide lifts places)
open SpreadLinkReserve (reserve)
open SpreadMassStep (cost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem reserve_for_interval (b k f m s : PTm n)
    (hk : Γ ⊢[PRAAx] wide k m) (hf : Γ ⊢[PRAAx] le one f)
    (hb : Γ ⊢[PRAAx] le (pw two (num 32)) b) (hm : Γ ⊢[PRAAx] le one m)
    (hs : Γ ⊢[PRAAx] le s m) :
    Γ ⊢[PRAAx] le (pw (cost f m) s) (pw b (quo k (num 8)*f)) := by
  have first : Γ ⊢[PRAAx] le (pw (cost f m) s) (reserve f m) := by
    unfold cost reserve
    exact le_congr (by ipra_pow_eq) (.eqRefl _)
      (pw_le_pw_exp Common.one_le_two (mul_le_mul_left (num 7*f*m) hs))
  refine le_trans first (le_trans ?_ (SpreadLinkReserve.binary b k f m hb hk hm hf))
  exact le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left _ (pw_one_le Common.one_le_two _))

theorem frame_volume (A B : PTm 2) (x P Q b k f ρ : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le Q (num 16*P))
    (hk : Γ ⊢[PRAAx] wide k (lifts ρ)) (hf : Γ ⊢[PRAAx] le one f)
    (hb : Γ ⊢[PRAAx] le (pw two (num 32)) b)
    (h : Γ ⊢[PRAAx] frameRows A B x P Q b k f (two*ρ+one)) :
    Γ ⊢[PRAAx] reverseVolume P Q k f ρ (segment A x k (two*ρ+one)) (segment B x k (two*ρ+one))
      (series k (pred (lifts ρ))) b (f*(two*ρ+one+quo k (num 8))) ⋏
      le (two*(f*(two*ρ+one+quo k (num 8)))) (k*f) := by
  have e : Γ ⊢[PRAAx] pred (lifts ρ) ≐ two*ρ+one :=
    (congrPred (by unfold lifts; ipra_ring : Γ ⊢[PRAAx] lifts ρ ≐ succ (two*ρ+one))).eqTrans
      (pred_succ _)
  have paid := reserve_for_interval b k f (lifts ρ) (two*ρ+one) hk hf hb
    (by unfold lifts; ipra_le!) (by unfold lifts; ipra_le!)
  have product := frame_product A B x P Q b k f (lifts ρ) (two*ρ+one) hp hq hf
    (by unfold lifts; ipra_le!) h
  refine .andI ?_ ?_
  · unfold reverseVolume places
    ipra_rw [e] using [subst_series]
    refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) product) ?_
    exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
      (mul_le_mul_left (segment B x k (two*ρ+one)*pw (pw Q (f*k)*pw b f) (two*ρ+one)) paid)
  · have q := Division.mul_quo_le (x := k) (Γ := Γ) (d := num 8) (c := num 7) (.eqRefl _)
    have bound : Γ ⊢[PRAAx] le (two*(two*ρ+one+quo k (num 8))) k := by
      unfold wide lifts at hk
      ipra_le! with [hk,q]
    exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right f bound)

#print axioms frame_volume

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
