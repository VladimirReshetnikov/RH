import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrincipalLevelPrimeWindowScan

/-!
# Reduction of the principal prime-window supply to dyadic windows with a free start

`PrincipalLevelPrimeWindowScan.allAvailable Q b W h` asks, for every index `i ≤ h`, for a prime
`p ≡ 1 (mod Q)` in the closed integer window `[lower b W i, upper b W i]`, where
`lower b W i = b^10 · 2^(2iW)` and `upper b W i = b^10 · 2^((2i+1)W)`.

* `upper_eq`: `upper b W i = 2^W · lower b W i`. Every window is the dyadic window `[L, 2^W · L]`
  of length `W` on the binary logarithmic scale, started at `L = lower b W i`.
* `lower_mono`, `upper_mono`: the endpoints increase with the index.
* `startSupply Q W E`: the object formula "for every `L` with `2^W ≤ L ≤ 2^(W^E)` there is a prime
  `p ≡ 1 (mod Q)` with `L ≤ p ≤ 2^W · L`". The window index, the base `b` and the number of windows
  do not occur in it.
* `all_available_of_start_supply`: `startSupply Q W E`, together with the two endpoint bounds
  `2^W ≤ lower b W 0` and `upper b W h ≤ 2^(W^E)`, gives `allAvailable Q b W h`.

All statements are derivations over arbitrary terms in an arbitrary context. The implication is
unconditional; `startSupply` itself is not derived here.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowSupplyReduction

open_ipra
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open PrimeRemainderPrincipalPrimeWindows (lower upper windowRow)
open PrincipalLevelPrimeWindowScan (allAvailable available intervalAvailable intervalRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The shape of the windows -/

/-- Every window has the form `[L, 2^W · L]` with `L` its lower endpoint. -/
theorem upper_eq (b W i : PTm n) : Γ ⊢[PRAAx] upper b W i ≐ pw two W*lower b W i := by
  unfold upper lower
  exact (congrMul (.eqRefl _) ((congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] (two*i+one)*W ≐ W+two*i*W) (.eqRefl two)).eqTrans
    (pw_add two W (two*i*W)))).eqTrans (by ipra_ring)

/-- The lower endpoints increase with the index. -/
theorem lower_mono (b W i j : PTm n) (hij : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] le (lower b W i) (lower b W j) :=
  mul_le_mul_left (pw b (num 10))
    (pw_le_pw_exp Common.one_le_two (mul_le_mul_right W (mul_le_mul_left two hij)))

/-- The upper endpoints increase with the index. -/
theorem upper_mono (b W i j : PTm n) (hij : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] le (upper b W i) (upper b W j) :=
  mul_le_mul_left (pw b (num 10))
    (pw_le_pw_exp Common.one_le_two
      (mul_le_mul_right W (add_le_add_right one (mul_le_mul_left two hij))))

/-! ### Closed integer intervals -/

ipra_subst intervalRow
ipra_subst intervalAvailable [subst_up_shift']

/-- A prime of the class in the interval witnesses the existence statement. -/
theorem interval_available_intro (Q lo hi p : PTm n) (row : Γ ⊢[PRAAx] intervalRow p Q lo hi) :
    Γ ⊢[PRAAx] intervalAvailable Q lo hi := by
  refine .exI p ?_; simpa [Syn.inst_zero, Syn.subst_inst_shift] using row

/-- Existence in an interval passes to every larger interval. -/
theorem interval_available_mono (Q lo hi lo' hi' : PTm n)
    (hlo : Γ ⊢[PRAAx] le lo' lo) (hhi : Γ ⊢[PRAAx] le hi hi')
    (h : Γ ⊢[PRAAx] intervalAvailable Q lo hi) : Γ ⊢[PRAAx] intervalAvailable Q lo' hi' := by
  refine .exE h ?_
  rw [Fm.shift, subst_intervalAvailable]
  exact interval_available_intro (Syn.shift Q) (Syn.shift lo') (Syn.shift hi') (var 0)
    (.andI Prf.hyp0.andE₁ (.andI Prf.hyp0.andE₂.andE₁
      (.andI (le_trans (Order.shift_le hlo).wk Prf.hyp0.andE₂.andE₂.andE₁)
        (le_trans Prf.hyp0.andE₂.andE₂.andE₂ (Order.shift_le hhi).wk))))

/-- The existence statement of one principal window is the interval statement at its endpoints. -/
theorem available_of_interval (Q b W i : PTm n)
    (h : Γ ⊢[PRAAx] intervalAvailable Q (lower b W i) (upper b W i)) :
    Γ ⊢[PRAAx] available Q b W i := by
  simpa [intervalAvailable, intervalRow, available, windowRow, Syn.shift] using h

/-- Conversely, a principal window with a prime gives the interval statement. -/
theorem interval_of_available (Q b W i : PTm n) (h : Γ ⊢[PRAAx] available Q b W i) :
    Γ ⊢[PRAAx] intervalAvailable Q (lower b W i) (upper b W i) := by
  simpa [intervalAvailable, intervalRow, available, windowRow, Syn.shift] using h

/-! ### Dyadic windows with a free start -/

/-- For every start `L` with `2^W ≤ L ≤ 2^(W^E)` there is a prime `p ≡ 1 (mod Q)` in the dyadic
window `[L, 2^W · L]`. The bound variable is the start `L`. -/
def startSupply (Q W E : PTm n) : Fm PTm n :=
  .all (le (pw two (Syn.shift W)) (var 0) ⟶ le (var 0) (pw two (pw (Syn.shift W) (Syn.shift E))) ⟶
    intervalAvailable (Syn.shift Q) (var 0) (pw two (Syn.shift W)*var 0))

ipra_subst startSupply [subst_up_shift']

/-- The supply at one admissible start. -/
theorem start_supply_at (Q W E L : PTm n) (supply : Γ ⊢[PRAAx] startSupply Q W E)
    (hlo : Γ ⊢[PRAAx] le (pw two W) L) (hhi : Γ ⊢[PRAAx] le L (pw two (pw W E))) :
    Γ ⊢[PRAAx] intervalAvailable Q L (pw two W*L) := by
  ipra_elim supply at L with [hlo, hhi] using [startSupply]

/-- One principal window from the supply with a free start: the start is the lower endpoint. -/
theorem available_of_start_supply (Q b W h E i : PTm n)
    (lo : Γ ⊢[PRAAx] le (pw two W) (lower b W zero))
    (hi : Γ ⊢[PRAAx] le (upper b W h) (pw two (pw W E)))
    (supply : Γ ⊢[PRAAx] startSupply Q W E)
    (live : Γ ⊢[PRAAx] le i h) : Γ ⊢[PRAAx] available Q b W i :=
  let L := lower b W i
  let read := upper_eq (Γ := Γ) b W i
  available_of_interval Q b W i (interval_available_mono Q L (pw two W*L) L (upper b W i) (le_refl L)
    (le_congr (.eqRefl _) read.eqSymm (le_refl _))
    (start_supply_at Q W E L supply (le_trans lo (lower_mono b W zero i (zero_le i)))
      (le_trans (le_congr (Common.mul_one_right L) read.eqSymm
        (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_right L (pw_one_le Common.one_le_two W))))
        (le_trans (upper_mono b W i h live) hi))))

/-- **The reduction.** The supply with a free start in the range `[2^W, 2^(W^E)]` gives the
principal prime-window supply, as soon as the first lower endpoint and the last upper endpoint lie
in that range. -/
theorem all_available_of_start_supply (Q b W h E : PTm n)
    (lo : Γ ⊢[PRAAx] le (pw two W) (lower b W zero))
    (hi : Γ ⊢[PRAAx] le (upper b W h) (pw two (pw W E)))
    (supply : Γ ⊢[PRAAx] startSupply Q W E) :
    Γ ⊢[PRAAx] allAvailable Q b W h := by
  unfold allAvailable
  ipra_enter [live] with [lo, hi, supply]
  exact available_of_start_supply _ _ _ _ _ (var 0) lo hi supply live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowSupplyReduction
