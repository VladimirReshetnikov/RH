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
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open PrimeRemainderPrincipalPrimeWindows (lower upper windowRow subst_lower subst_upper)
open PrincipalLevelPrimeWindowScan (allAvailable available intervalAvailable intervalRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The shape of the windows -/

/-- Every window has the form `[L, 2^W · L]` with `L` its lower endpoint. -/
theorem upper_eq (b W i : PTm n) : Γ ⊢[PRAAx] upper b W i ≐ pw two W*lower b W i := by
  have e : Γ ⊢[PRAAx] (two*i+one)*W ≐ W+two*i*W := by ipra_ring
  have split : Γ ⊢[PRAAx] pw two ((two*i+one)*W) ≐ pw two W*pw two (two*i*W) :=
    (congrAp2 powF e (.eqRefl two)).eqTrans (pw_add two W (two*i*W))
  unfold upper lower
  exact (congrMul (.eqRefl _) split).eqTrans (by ipra_ring)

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

ipra_subst intervalRow [subst_ap1, subst_le, rem, subst_ap2, one]
ipra_subst intervalAvailable [subst_intervalRow, subst_up_shift']

/-- A prime of the class in the interval witnesses the existence statement. -/
theorem interval_available_intro (Q lo hi p : PTm n) (row : Γ ⊢[PRAAx] intervalRow p Q lo hi) :
    Γ ⊢[PRAAx] intervalAvailable Q lo hi := by
  refine .exI p ?_
  simpa only [subst_intervalRow, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] using row

private theorem shift_le {a c : PTm n} (ψ : Fm PTm (n+1)) (h : Γ ⊢[PRAAx] le a c) :
    (ψ :: Γ.map Fm.shift) ⊢[PRAAx] le (Syn.shift a) (Syn.shift c) := by
  simpa only [Fm.shift, Syn.shift, subst_le] using h.shift.wk (ψ := ψ)

/-- Existence in an interval passes to every larger interval. -/
theorem interval_available_mono (Q lo hi lo' hi' : PTm n)
    (hlo : Γ ⊢[PRAAx] le lo' lo) (hhi : Γ ⊢[PRAAx] le hi hi')
    (h : Γ ⊢[PRAAx] intervalAvailable Q lo hi) : Γ ⊢[PRAAx] intervalAvailable Q lo' hi' := by
  refine .exE h ?_
  change _ ⊢[PRAAx] (intervalAvailable Q lo' hi').subst (fun j => var j.succ)
  rw [subst_intervalAvailable]
  let ψ := intervalRow (var 0) (Syn.shift Q) (Syn.shift lo) (Syn.shift hi)
  have row : (ψ :: Γ.map Fm.shift) ⊢[PRAAx] ψ := Prf.hyp0
  exact interval_available_intro (Syn.shift Q) (Syn.shift lo') (Syn.shift hi') (var 0)
    (.andI row.andE₁ (.andI row.andE₂.andE₁
      (.andI (le_trans (shift_le ψ hlo) row.andE₂.andE₂.andE₁)
        (le_trans row.andE₂.andE₂.andE₂ (shift_le ψ hhi)))))

/-- The existence statement of one principal window is the interval statement at its endpoints. -/
theorem available_of_interval (Q b W i : PTm n)
    (h : Γ ⊢[PRAAx] intervalAvailable Q (lower b W i) (upper b W i)) :
    Γ ⊢[PRAAx] available Q b W i := by
  have lo : Syn.shift (lower b W i) = lower (Syn.shift b) (Syn.shift W) (Syn.shift i) :=
    subst_lower _ b W i
  have hi : Syn.shift (upper b W i) = upper (Syn.shift b) (Syn.shift W) (Syn.shift i) :=
    subst_upper _ b W i
  simpa only [intervalAvailable, intervalRow, available, windowRow, lo, hi] using h

/-- Conversely, a principal window with a prime gives the interval statement. -/
theorem interval_of_available (Q b W i : PTm n) (h : Γ ⊢[PRAAx] available Q b W i) :
    Γ ⊢[PRAAx] intervalAvailable Q (lower b W i) (upper b W i) := by
  have lo : Syn.shift (lower b W i) = lower (Syn.shift b) (Syn.shift W) (Syn.shift i) :=
    subst_lower _ b W i
  have hi : Syn.shift (upper b W i) = upper (Syn.shift b) (Syn.shift W) (Syn.shift i) :=
    subst_upper _ b W i
  simpa only [intervalAvailable, intervalRow, available, windowRow, lo, hi] using h

/-! ### Dyadic windows with a free start -/

/-- For every start `L` with `2^W ≤ L ≤ 2^(W^E)` there is a prime `p ≡ 1 (mod Q)` in the dyadic
window `[L, 2^W · L]`. The bound variable is the start `L`. -/
def startSupply (Q W E : PTm n) : Fm PTm n :=
  .all (le (pw two (Syn.shift W)) (var 0) ⟶ le (var 0) (pw two (pw (Syn.shift W) (Syn.shift E))) ⟶
    intervalAvailable (Syn.shift Q) (var 0) (pw two (Syn.shift W)*var 0))

ipra_subst startSupply [subst_intervalAvailable, subst_le, subst_ap2, subst_up_shift']

/-- The supply at one admissible start. -/
theorem start_supply_at (Q W E L : PTm n) (supply : Γ ⊢[PRAAx] startSupply Q W E)
    (hlo : Γ ⊢[PRAAx] le (pw two W) L) (hhi : Γ ⊢[PRAAx] le L (pw two (pw W E))) :
    Γ ⊢[PRAAx] intervalAvailable Q L (pw two W*L) := by
  ipra_elim supply at L with [hlo, hhi]
    using [startSupply, subst_intervalAvailable, subst_le, subst_ap2]

/-- One principal window from the supply with a free start: the start is the lower endpoint. -/
theorem available_of_start_supply (Q b W h E i : PTm n)
    (lo : Γ ⊢[PRAAx] le (pw two W) (lower b W zero))
    (hi : Γ ⊢[PRAAx] le (upper b W h) (pw two (pw W E)))
    (supply : Γ ⊢[PRAAx] startSupply Q W E)
    (live : Γ ⊢[PRAAx] le i h) : Γ ⊢[PRAAx] available Q b W i := by
  let L := lower b W i
  have read := upper_eq (Γ := Γ) b W i
  have start : Γ ⊢[PRAAx] le (pw two W) L := le_trans lo (lower_mono b W zero i (zero_le i))
  have stop : Γ ⊢[PRAAx] le L (pw two (pw W E)) :=
    le_trans (le_congr (Common.mul_one_right L) read.eqSymm
      (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_right L (pw_one_le Common.one_le_two W))))
      (le_trans (upper_mono b W i h live) hi)
  have found := start_supply_at Q W E L supply start stop
  exact available_of_interval Q b W i
    (interval_available_mono Q L (pw two W*L) L (upper b W i) (le_refl L)
      (le_congr (.eqRefl _) read.eqSymm (le_refl _)) found)

/-- **The reduction.** The supply with a free start in the range `[2^W, 2^(W^E)]` gives the
principal prime-window supply, as soon as the first lower endpoint and the last upper endpoint lie
in that range. -/
theorem all_available_of_start_supply (Q b W h E : PTm n)
    (lo : Γ ⊢[PRAAx] le (pw two W) (lower b W zero))
    (hi : Γ ⊢[PRAAx] le (upper b W h) (pw two (pw W E)))
    (supply : Γ ⊢[PRAAx] startSupply Q W E) :
    Γ ⊢[PRAAx] allAvailable Q b W h := by
  refine .allI (.impI ?_)
  let ψ : Fm PTm (n+1) := le (var 0) (Syn.shift h)
  have lo' : (ψ :: Γ.map Fm.shift) ⊢[PRAAx]
      le (pw two (Syn.shift W)) (lower (Syn.shift b) (Syn.shift W) zero) := by
    simpa only [Fm.shift, Syn.shift, subst_le, subst_lower, subst_ap2, PTm.subst_succ,
      PTm.subst_zero] using lo.shift.wk (ψ := ψ)
  have hi' : (ψ :: Γ.map Fm.shift) ⊢[PRAAx]
      le (upper (Syn.shift b) (Syn.shift W) (Syn.shift h))
        (pw two (pw (Syn.shift W) (Syn.shift E))) := by
    simpa only [Fm.shift, Syn.shift, subst_le, subst_upper, subst_ap2, PTm.subst_succ,
      PTm.subst_zero] using hi.shift.wk (ψ := ψ)
  have supply' : (ψ :: Γ.map Fm.shift) ⊢[PRAAx]
      startSupply (Syn.shift Q) (Syn.shift W) (Syn.shift E) := by
    simpa only [Fm.shift, Syn.shift, subst_startSupply] using supply.shift.wk (ψ := ψ)
  exact available_of_start_supply (Syn.shift Q) (Syn.shift b) (Syn.shift W) (Syn.shift h)
    (Syn.shift E) (var 0) lo' hi' supply' Prf.hyp0

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowSupplyReduction
