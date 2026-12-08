import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BlockCoverPole

/-!
# A grid placed at the start of a scale block

`BlockCoverPole.block_pole_contradiction` works with a grid `g₀`, a configuration `s₀`, a
representative cutoff `n₀` and the block grid `blockGrid g₀ s₀ n₀`, and keeps as hypotheses the
arithmetic guards `ready`, `room`, `cutoffCap`, `low`, `startRoom`, `demandRoom` at the base datum
`x`. This module chooses the clocks, the offset and the cap of `g₀` and the representative `n₀` so
that the four guards on the block (`cutoffCap`, `low`, `startRoom`, `demandRoom`) hold; the guards
`ready` and `room` are derived in `BlockGridRoom`.

## The choice

The data are a grid `g` (it supplies the kernel, the shift `u/v`, the near order `j`, the barrier
clock, the centres and a requested dyadic clock), a configuration `s₀`, and two programs of the
datum: a demand bound `F` and a block floor `L`. With `e = 62501 + 214 (j + 1)` the exponent of the
scale (`scaleExponent`):

* the doubling budget `D = 2 + ⌊2 F v / u⌋` (`doublingBudget`): the number of doublings of the
  window of the argument floor `F`;
* the block number `M = D + L + 1` (`blockNumber`);
* the representative cutoff `n₀ = 2 ^ (e M)` (`representative`): the first cutoff of the block of
  index `M`;
* the log clock `p` of the frozen configuration `atNear s₀ n₀ (j + 1)` at the left modulus
  (`frozenLog`), so that the mesh of the block grid is the mesh of its log clock;
* the dyadic clock `c = p ∸ (p ∸ c_g) = min(p, c_g)` (`chosenClock`);
* the offset `2 ^ c · (n₀ ∸ 2)`, so that the first node cutoff is `n₀` (`first_cutoff_eq`);
* the cap `n₀ + 2 ^ D` (the field `source.cutoff`).

`chosenGrid g s₀ F L` is `g` with these four fields, and `frozenGrid g s₀ F L` its block grid at the
representative `n₀`.

## Results (arbitrary terms, arbitrary context)

At the datum `x`, with `e`, `M`, `n₀` the values of the programs above:

* `representative_in_block`: `n₀ = 2 ^ (e M)` lies in the block of index `M`;
* `index_eq`: the block index of `n₀` is `M`;
* `first_cutoff_eq`: the first node cutoff of the frozen grid is `n₀`;
* `chosen_low`: the guard `low`;
* `chosen_start_room`: the guard `startRoom`, `2 n₀ < 2 ^ (e (M + 1))`, since `e ≥ 2`;
* `chosen_demand_room`: the guard `demandRoom` for every `d ≤ D(x)`, since `d + 1 ≤ M ≤ e (M + 1)`;
* `chosen_cutoff_cap`: the guard `cutoffCap` for every `d ≤ D(x)`.

Not proved here: nothing is assumed beyond the displayed hypothesis `d ≤ D(x)`. That the number of
doublings of the schedule is at most `D(x)` follows from a bound `F₀ ≤ F(x)` on its largest
argument floor (`BlockGridPole`); the bound itself is a hypothesis there.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockGridChoice

open_ipra
open LeanProofs.IPRA.Analysis
open ActualScheduleFamily (baseDoublings)
open BlockCoverFloor (subst_baseDoublings)
open NearRowsBlockGrid (blockExponent blockGrid blockHigh blockIndex blockLow blockOrder)
open NearRowsBlockScale (blockEnd blockStart quotient_log_unique)
open PrimeRemainderCofinalNearScale (atNear nearExponent)
open PrimeRemainderDyadicLaplaceQuadrature (Grid integerCutoff nodeDen nodeNum)
open PrimeRemainderPairedSourceConfiguration (Inputs sourceStages)
open SignedGammaWindowSelection.Grid (scalarAt)

/-! ### The chosen programs -/

/-- The doubling budget `D = 2 + ⌊2 F v / u⌋` of the demand bound `F`. -/
def doublingBudget (g : Grid) (F : PTm 1) : PTm 1 := baseDoublings g F (var 0)

/-- The block number `M = D + L + 1`. -/
def blockNumber (g : Grid) (F L : PTm 1) : PTm 1 := succ (doublingBudget g F+L)

/-- The exponent `e = 62501 + 214 (j + 1)` of the scale. -/
def scaleExponent (g : Grid) : PTm 1 := nearExponent (succ g.nearOrder)

/-- The representative cutoff `n₀ = 2 ^ (e M)`, the first cutoff of the block of index `M`. -/
def representative (g : Grid) (F L : PTm 1) : PTm 1 := pw two (scaleExponent g*blockNumber g F L)

/-- The log clock of the frozen configuration at the left modulus. -/
def frozenLog (g : Grid) (s₀ : Inputs) (F L : PTm 1) : PTm 1 :=
  (sourceStages (atNear s₀ (representative g F L) (succ g.nearOrder)) s₀.leftModulus).log

/-- The dyadic clock `p ∸ (p ∸ c_g)`: the requested clock, cut at the frozen log clock. -/
def chosenClock (g : Grid) (s₀ : Inputs) (F L : PTm 1) : PTm 1 :=
  monus (frozenLog g s₀ F L) (monus (frozenLog g s₀ F L) g.gridClock)

/-- **The chosen grid.** `g` with the dyadic clock `chosenClock`, the log clock `frozenLog`, the
offset `2 ^ c · (n₀ ∸ 2)` and the cap `n₀ + 2 ^ D`. -/
def chosenGrid (g : Grid) (s₀ : Inputs) (F L : PTm 1) : Grid :=
  { g with
    source := { g.source with cutoff := representative g F L+pw two (doublingBudget g F) }
    offset := pw two (chosenClock g s₀ F L)*monus (representative g F L) two
    gridClock := chosenClock g s₀ F L
    logClock := frozenLog g s₀ F L }

/-- The block grid of the chosen grid at the representative cutoff. -/
abbrev frozenGrid (g : Grid) (s₀ : Inputs) (F L : PTm 1) : Grid :=
  blockGrid (chosenGrid g s₀ F L) s₀ (representative g F L)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Readings at the datum -/

theorem doubling_budget_at (g : Grid) (F : PTm 1) (x : PTm n) :
    scalarAt (doublingBudget g F) x = baseDoublings g (scalarAt F x) x := by
  simp only [doublingBudget, scalarAt, subst_baseDoublings, Syn.subst_var]

theorem block_number_at (g : Grid) (F L : PTm 1) (x : PTm n) :
    scalarAt (blockNumber g F L) x = succ (baseDoublings g (scalarAt F x) x+scalarAt L x) := by
  simp only [blockNumber, doublingBudget, scalarAt, PTm.subst_succ, PTm.subst_add,
    subst_baseDoublings, Syn.subst_var]

theorem representative_at (g : Grid) (F L : PTm 1) (x : PTm n) :
    scalarAt (representative g F L) x =
      pw two (scalarAt (scaleExponent g) x*scalarAt (blockNumber g F L) x) := by
  simp only [representative, scalarAt, PTm.subst_mul, subst_ap2, PTm.subst_succ, PTm.subst_zero]

theorem cap_at (g : Grid) (s₀ : Inputs) (F L : PTm 1) (x : PTm n) :
    scalarAt (frozenGrid g s₀ F L).source.cutoff x =
      scalarAt (representative g F L) x+pw two (baseDoublings g (scalarAt F x) x) := by
  rw [← doubling_budget_at]
  show scalarAt (representative g F L+pw two (doublingBudget g F)) x = _
  simp only [scalarAt, PTm.subst_add, subst_ap2, PTm.subst_succ, PTm.subst_zero]

theorem offset_at (g : Grid) (s₀ : Inputs) (F L : PTm 1) (x : PTm n) :
    scalarAt (frozenGrid g s₀ F L).offset x =
      pw two (scalarAt (chosenClock g s₀ F L) x)*monus (scalarAt (representative g F L) x) two := by
  show scalarAt (pw two (chosenClock g s₀ F L)*monus (representative g F L) two) x = _
  simp only [scalarAt, PTm.subst_mul, subst_ap2, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero]

/-! ### Arithmetic of the scale -/

theorem exponent_large (g : Grid) (x : PTm n) :
    Γ ⊢[PRAAx] le (num 62501) (scalarAt (scaleExponent g) x) := by
  have read : scalarAt (scaleExponent g) x = num 62501+num 214*scalarAt (succ g.nearOrder) x := by
    simp [scaleExponent, scalarAt, nearExponent, PTm.subst_num]
  rw [read]
  exact le_add_right _ _

theorem exponent_two (g : Grid) (x : PTm n) :
    Γ ⊢[PRAAx] le two (scalarAt (scaleExponent g) x) :=
  le_trans (le_of_eq_add (d := num 62499) (by ipra_ring)) (exponent_large g x)

theorem exponent_positive (g : Grid) (x : PTm n) :
    Γ ⊢[PRAAx] le one (scalarAt (scaleExponent g) x) :=
  le_trans Common.one_le_two (exponent_two g x)

/-- The powers of two are strictly increasing. -/
theorem pow_two_strict {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lt (pw two a) (pw two b) := by
  have one_two : Γ ⊢[PRAAx] lt one two := le_refl two
  have step : Γ ⊢[PRAAx] lt (pw two a) (pw two (succ a)) :=
    lt_congr (Common.mul_one_right _) (pw_succ two a).eqSymm
      (Order.mul_lt_mul_left (pw_one_le Common.one_le_two a) one_two)
  exact lt_of_lt_of_le step (pw_le_pw_exp Common.one_le_two h)

/-- The value of the representative is `2 ^ (e M)`. -/
theorem representative_eq (g : Grid) (F L : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (representative g F L) x ≐
      pw two (scalarAt (scaleExponent g) x*scalarAt (blockNumber g F L) x) := by
  rw [representative_at]
  exact .eqRefl _

/-- **The representative lies in the block of index `M`.** -/
theorem representative_in_block (g : Grid) (F L : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (blockStart (scalarAt (scaleExponent g) x) (scalarAt (blockNumber g F L) x))
        (scalarAt (representative g F L) x) ⋏
      lt (scalarAt (representative g F L) x)
        (blockEnd (scalarAt (scaleExponent g) x) (scalarAt (blockNumber g F L) x)) := by
  let e := scalarAt (scaleExponent g) x
  let M := scalarAt (blockNumber g F L) x
  have hN := representative_eq (Γ := Γ) g F L x
  have exps : Γ ⊢[PRAAx] lt (e*M) (e*succ M) := by
    have more : Γ ⊢[PRAAx] le (e*M+one) (e*M+e) := add_le_add_left (e*M) (exponent_positive g x)
    exact le_congr (by ipra_ring) (by ipra_ring) more
  exact .andI (le_congr (.eqRefl _) hN.eqSymm (le_refl _))
    (lt_congr hN.eqSymm (.eqRefl _) (pow_two_strict exps))

/-- **The block index of the representative is `M`.** -/
theorem index_eq (g : Grid) (s₀ : Inputs) (F L : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] blockIndex (chosenGrid g s₀ F L) (representative g F L) x ≐
      scalarAt (blockNumber g F L) x := by
  have both := representative_in_block (Γ := Γ) g F L x
  exact quotient_log_unique _ _ _ (exponent_positive g x) both.andE₁ both.andE₂

/-! ### The first node cutoff -/

/-- **The first node cutoff of the frozen grid is the representative.** -/
theorem first_cutoff_eq (g : Grid) (s₀ : Inputs) (F L : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] integerCutoff (frozenGrid g s₀ F L) zero x ≐ scalarAt (representative g F L) x := by
  let c := scalarAt (chosenClock g s₀ F L) x
  let N := scalarAt (representative g F L) x
  let b : PTm n := pw two c
  let w := monus N two
  have unfolded : integerCutoff (frozenGrid g s₀ F L) zero x =
      succ (quo (b+(scalarAt (frozenGrid g s₀ F L).offset x+zero)) b) := rfl
  rw [unfolded, offset_at]
  have hb : Γ ⊢[PRAAx] b ≐ succ (pred b) := Common.pos_of_one_le (pw_one_le Common.one_le_two c)
  have sum : Γ ⊢[PRAAx] b+(b*w+zero) ≐ b*succ w := by ipra_ring
  have q : Γ ⊢[PRAAx] quo (b+(b*w+zero)) b ≐ succ w := Division.quo_eq_mul hb sum
  have big : Γ ⊢[PRAAx] le two N := by
    have pos : Γ ⊢[PRAAx] le one (scalarAt (scaleExponent g) x*scalarAt (blockNumber g F L) x) :=
      Common.one_le_mul _ _ (exponent_positive g x) (by rw [block_number_at]; exact Common.one_le_succ _)
    exact le_congr (.eqRefl _) (representative_eq g F L x).eqSymm (le_base_pw pos)
  have split : Γ ⊢[PRAAx] N ≐ two+w := eq_add_of_le big
  have read : Γ ⊢[PRAAx] two+w ≐ succ (succ w) := by ipra_ring
  exact (congrSucc q).eqTrans (read.eqSymm.eqTrans split.eqSymm)

/-! ### The block guards -/

/-- **The guard `low`.** -/
theorem chosen_low (g : Grid) (s₀ : Inputs) (F L : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (blockLow (chosenGrid g s₀ F L) (representative g F L) x)
      (integerCutoff (frozenGrid g s₀ F L) zero x) := by
  have start : Γ ⊢[PRAAx] blockLow (chosenGrid g s₀ F L) (representative g F L) x ≐
      blockStart (scalarAt (scaleExponent g) x) (scalarAt (blockNumber g F L) x) :=
    congrAp2 powF (congrMul (.eqRefl _) (index_eq g s₀ F L x)) (.eqRefl two)
  exact le_congr start.eqSymm (first_cutoff_eq g s₀ F L x).eqSymm
    (representative_in_block g F L x).andE₁

/-- The block end of the representative is `2 ^ (e (M + 1))`. -/
theorem high_eq (g : Grid) (s₀ : Inputs) (F L : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] blockHigh (chosenGrid g s₀ F L) (representative g F L) x ≐
      pw two (scalarAt (scaleExponent g) x*succ (scalarAt (blockNumber g F L) x)) :=
  congrAp2 powF (congrMul (.eqRefl _) (congrSucc (index_eq g s₀ F L x))) (.eqRefl two)

/-- **The guard `startRoom`.** The first node cutoff `2 ^ (e M)` lies in the lower half of its
block, because `e ≥ 2`. -/
theorem chosen_start_room (g : Grid) (s₀ : Inputs) (F L : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] lt (two*integerCutoff (frozenGrid g s₀ F L) zero x)
      (blockHigh (chosenGrid g s₀ F L) (representative g F L) x) := by
  let e := scalarAt (scaleExponent g) x
  let M := scalarAt (blockNumber g F L) x
  have first : Γ ⊢[PRAAx] two*integerCutoff (frozenGrid g s₀ F L) zero x ≐ pw two (succ (e*M)) :=
    (congrMul (.eqRefl two) ((first_cutoff_eq g s₀ F L x).eqTrans (representative_eq g F L x))).eqTrans
      ((mul_comm _ _).eqTrans (pw_succ two (e*M)).eqSymm)
  have exps : Γ ⊢[PRAAx] lt (succ (e*M)) (e*succ M) := by
    have more : Γ ⊢[PRAAx] le (e*M+two) (e*M+e) := add_le_add_left (e*M) (exponent_two g x)
    exact le_congr (by ipra_ring) (by ipra_ring) more
  exact lt_congr first.eqSymm (high_eq g s₀ F L x).eqSymm (pow_two_strict exps)

/-- **The guard `demandRoom`** for every number of doublings `d ≤ D(x)`. -/
theorem chosen_demand_room (g : Grid) (s₀ : Inputs) (F L : PTm 1) (d x : PTm n)
    (hd : Γ ⊢[PRAAx] le d (baseDoublings g (scalarAt F x) x)) :
    Γ ⊢[PRAAx] le (succ d)
      (blockExponent (chosenGrid g s₀ F L) x*succ (blockIndex (chosenGrid g s₀ F L) (representative g F L) x)) := by
  let e := scalarAt (scaleExponent g) x
  let M := scalarAt (blockNumber g F L) x
  have below : Γ ⊢[PRAAx] le (succ d) M := by
    show Γ ⊢[PRAAx] le (succ d) (scalarAt (blockNumber g F L) x)
    rw [block_number_at]
    exact Order.succ_le_succ (le_trans hd (le_add_right _ _))
  have scaled : Γ ⊢[PRAAx] le M (e*M) :=
    le_congr (one_mul M) (.eqRefl _) (mul_le_mul_right M (exponent_positive g x))
  have next : Γ ⊢[PRAAx] le (e*M) (e*succ M) := mul_le_mul_left e (le_succ_self M)
  have read : Γ ⊢[PRAAx] e*succ M ≐
      blockExponent (chosenGrid g s₀ F L) x*succ (blockIndex (chosenGrid g s₀ F L) (representative g F L) x) :=
    congrMul (.eqRefl _) (congrSucc (index_eq g s₀ F L x)).eqSymm
  exact le_congr (.eqRefl _) read (le_trans below (le_trans scaled next))

/-- **The guard `cutoffCap`** for every number of doublings `d ≤ D(x)`: the last cutoff
`n₀ + 2 ^ d` is at most the cap `n₀ + 2 ^ D`. -/
theorem chosen_cutoff_cap (g : Grid) (s₀ : Inputs) (F L : PTm 1) (d x : PTm n)
    (hd : Γ ⊢[PRAAx] le d (baseDoublings g (scalarAt F x) x)) :
    Γ ⊢[PRAAx] le (integerCutoff (frozenGrid g s₀ F L) zero x+pw two d)
      (scalarAt (chosenGrid g s₀ F L).source.cutoff x) := by
  have read : scalarAt (chosenGrid g s₀ F L).source.cutoff x =
      scalarAt (representative g F L) x+pw two (baseDoublings g (scalarAt F x) x) :=
    cap_at g s₀ F L x
  rw [read]
  exact add_le_add₂ (le_congr (.eqRefl _) (first_cutoff_eq g s₀ F L x) (le_refl _))
    (pw_le_pw_exp Common.one_le_two hd)

#print axioms first_cutoff_eq
#print axioms chosen_low
#print axioms chosen_start_room
#print axioms chosen_demand_room
#print axioms chosen_cutoff_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockGridChoice
