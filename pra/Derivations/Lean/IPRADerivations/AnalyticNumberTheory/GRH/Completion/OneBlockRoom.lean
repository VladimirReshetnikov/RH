import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OneBlockChoice

/-!
# The factorial horizon pays the whole continuation window

For the grid `oneFrozen g s₀ F` of `OneBlockChoice` (first node at `n₀ = 2 ^ (e M)`, window of
`N = 2 ^ D · n₀ · b` nodes, `b = 2 ^ c` the dyadic denominator, `m` the mesh factor of the grid and
`H` the factorial horizon of its source) this module proves the room condition of the window

  `2 · N · m = 2 · 2 ^ D · n₀ · b · m ≤ H!`                                    (`one_room`).

## The proof

* `b · m = mesh p = 4 · 2 ^ p`, `p` the log clock (`c ≤ p` by the choice of `c`), so
  `2 · N · m = mesh p · 2 ^ K` with `K = D + e M + 1`;
* the horizon pays `mesh p · (S + 1) ≤ H`, `S` the coarse denominator of the shared grid, and
  `(2 ^ M) ^ 3 ≤ S` (the scale of the frozen configuration is `2 ^ M`, `BlockGridRoom.frozen_scale_eq`);
* `K ≤ (2 ^ M) ^ 3`: from `M + 1 ≤ 2 ^ M`, `D ≤ M` and `e ≤ M`. The last one holds because the block
  floor `L` is at least the exponent `e` (`exponent_le_floor`: the cutoff floor of the cofinal near
  bound at the order `t` is at least `2 ^ (e_t · e_t) ≥ e_t`, read off from
  `PrimeRemainderCofinalNearScale.cofinal_guards`), and `M = D + L + 1`;
* factorial growth: `mesh p · 2 ^ K ≤ (mesh p)! · (mesh p + 1) ^ K ≤ (mesh p + K)! ≤ H!`, since
  `mesh p + K ≤ mesh p · (S + 1) ≤ H` (`fact_mono`, `Primes.factorial_interval`).

So the room condition needs no hypothesis: the block index `M` is above the block floor, which is
above the exponent of the scale, and the coarse denominator pays the cube of the scale `2 ^ M`.

Not proved here: nothing is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneBlockRoom

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus (le_fact)
open ActualScheduleFamily (baseDoublings)
open BlockGridChoice
  (blockNumber block_number_at chosenClock chosenGrid frozenLog representative_eq scaleExponent)
open BlockGridRoom (clock_le coarse_floor_ge frozen_scale_eq source_horizon_floor)
open NearRowsBlockGrid (blockConfig)
open OneBlockChoice (oneChosen oneClock oneFloor oneFrozen oneGrid oneNumber oneRep oneWindow orderGrid)
open GaussianCoefficientNameBounds (unit)
open PrimeRemainderCofinalNearScale (atNear cofinal_guards cutoffFloor nearExponent)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderDyadicCutoffBound (dyadic_mesh_factor meshFactor)
open PrimeRemainderDyadicLaplaceQuadrature (Grid meshScale nodeDen)
open PrimeRemainderPairedSourceConfiguration (Inputs commonGrid coarse_grid_paid harmonicHorizon harmonic_horizons_paid)
open SignedGammaWindowSelection.Grid (scalarAt)

/-! ### The block floor is above the exponent of the scale -/

/-- **The cutoff floor of the cofinal near bound is at least its exponent** `e_t = 62501 + 214 t`
(in the empty context, as a statement about the programs of the datum). -/
theorem exponent_le_floor_open (s : Inputs) (t : PTm 1) :
    ([] : List (Fm PTm 1)) ⊢[PRAAx] le (nearExponent t) (cutoffWithPlaces s t) := by
  have g := cofinal_guards (Γ := []) s (cutoffFloor s t) t (le_refl _)
  have an := le_trans (le_base_pw (by unfold nearExponent; ipra_le!)) g.andE₁.andE₁
  exact le_trans (by ipra_le! with [g.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂, an]) (le_add_right _ _)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The cutoff floor is at least the exponent**, at the datum `x`. -/
theorem exponent_le_floor (s : Inputs) (t : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (scalarAt (nearExponent t) x) (scalarAt (cutoffWithPlaces s t) x) := by
  simpa only [subst_le, scalarAt] using ((exponent_le_floor_open s t).subst (fun _ => x)).ofNil (Γ := Γ)

/-! ### Monotonicity of the factorial -/

theorem fact_mono {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx] le (fact a) (fact b) :=
  le_congr (.eqRefl _) (congrAp2 factF (eq_add_of_le h).eqSymm (.eqRefl zero)) (by
    show Γ ⊢[PRAAx] le (fact a) (fact (a+monus b a))
    ipra_le! with [(LeanProofs.IPRA.AnalyticNumberTheory.Primes.factorial_interval (Γ := Γ) a (monus b a)).andE₁,
      pw_one_le (Common.one_le_succ a) (monus b a)])

/-- `m · 2 ^ K ≤ H!` when `1 ≤ m` and `m + K ≤ H`. -/
theorem mul_pow_le_fact {m K H : PTm n} (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] le (m+K) H) :
    Γ ⊢[PRAAx] le (m*pw two K) (fact H) := by
  ipra_le! with [le_fact (Γ := Γ) m, pw_le_pw K (Order.succ_le_succ hm),
    (LeanProofs.IPRA.AnalyticNumberTheory.Primes.factorial_interval (Γ := Γ) m K).andE₁, fact_mono h]

/-! ### The room of the window -/

/-- **The room condition of the whole window**: `2 · (2 ^ D · n₀ · b) · m ≤ H!`. -/
theorem one_room (g : Grid) (s₀ : Inputs) (F : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (two*(oneWindow g s₀ F x*meshScale (oneFrozen g s₀ F) x))
      (fact (scalarAt (oneFrozen g s₀ F).source.horizon x)) := by
  let s := blockConfig (oneChosen g s₀ F) s₀ (oneRep g s₀ F)
  let p := scalarAt (frozenLog (orderGrid g F) s₀ F (oneFloor g s₀ F)) x
  let c := scalarAt (oneClock g s₀ F) x
  let D := baseDoublings (orderGrid g F) (scalarAt F x) x
  let e := scalarAt (scaleExponent (orderGrid g F)) x
  let M := scalarAt (oneNumber g s₀ F) x
  let Lx := scalarAt (oneFloor g s₀ F) x
  let S := scalarAt (commonGrid s).denominator x
  let H := scalarAt (oneFrozen g s₀ F).source.horizon x
  let Y := pw two M; let K := succ (D+e*M); let mp := GammaEulerConstantName.mesh p
  -- the mesh: `b · m = mesh p`
  have hmesh := dyadic_mesh_factor (Γ := Γ) p c (clock_le (orderGrid g F) s₀ F (oneFloor g s₀ F) x)
  have hm1 : Γ ⊢[PRAAx] le one mp := GammaEulerConstantName.mesh_positive p
  -- the horizon pays `mesh p · (S + 1)`
  have hH : Γ ⊢[PRAAx] le (mp*succ S) H :=
    le_trans (source_horizon_floor s s.leftModulus x) (harmonic_horizons_paid s x).andE₁
  -- the coarse denominator pays the cube of the scale `2 ^ M`
  have hS : Γ ⊢[PRAAx] le (pw Y (num 3)) S :=
    le_congr (congrAp2 powF (.eqRefl _) (frozen_scale_eq (orderGrid g F) s₀ F (oneFloor g s₀ F) x)) (.eqRefl _)
      (le_trans (coarse_floor_ge _ _ _ _ _) (coarse_grid_paid s x).andE₂.andE₂)
  have cube : Γ ⊢[PRAAx] pw Y (num 3) ≐ (Y*Y)*Y :=
    (pw_succ Y _).eqTrans (congrMul ((pw_succ Y _).eqTrans (congrMul (pw_one Y) (.eqRefl Y))) (.eqRefl Y))
  -- `K ≤ S`
  have hMeq : Γ ⊢[PRAAx] M ≐ succ (D+Lx) := by
    show Γ ⊢[PRAAx] scalarAt (blockNumber (orderGrid g F) F (oneFloor g s₀ F)) x ≐ _
    rw [block_number_at]; exact .eqRefl _
  have heL : Γ ⊢[PRAAx] le e Lx := exponent_le_floor s₀ (NearRowsBlockGrid.blockOrder (orderGrid g F)) x
  have hY : Γ ⊢[PRAAx] le (succ M) Y := by
    dsimp only [Y]; rw [show M = succ (D+Lx) from block_number_at _ F _ x]; exact lt_pw_two_self _
  have he : Γ ⊢[PRAAx] le e M := by ipra_le! with [hMeq, heL]
  have hK : Γ ⊢[PRAAx] le (succ (D+e*M)) (succ M*succ M) := by ipra_le! with [hMeq, mul_le_mul_right M he]
  have hKS : Γ ⊢[PRAAx] le K S := by
    dsimp only [K]; ipra_le! with [hK, Common.mul_le_mul (Common.mul_le_mul hY hY) hY, cube, hS]
  -- `mesh p + K ≤ H`
  have hmK : Γ ⊢[PRAAx] le (mp+K) H := le_trans (add_le_add_left mp hKS) (by ipra_le! with [hH, hm1])
  -- the left side is `mesh p · 2 ^ K`
  have hmul : Γ ⊢[PRAAx] mp*pw two K ≐ (unit c*meshFactor p c)*((pw two D*scalarAt (oneRep g s₀ F) x)*two) :=
    congrMul hmesh.andE₂ ((pw_succ two (D+e*M)).eqTrans
      (congrMul ((pw_add two D (e*M)).eqTrans
        (congrMul (.eqRefl _) (representative_eq (orderGrid g F) F (oneFloor g s₀ F) x).eqSymm)) (.eqRefl two)))
  show Γ ⊢[PRAAx] le (two*((pw two D*(scalarAt (oneRep g s₀ F) x*unit c))*meshFactor p c)) (fact H)
  ipra_le! with [mul_pow_le_fact hm1 hmK, hmul]

#print axioms exponent_le_floor
#print axioms fact_mono
#print axioms one_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneBlockRoom
