import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BlockNodesGuard

/-!
# A grid whose whole continuation window lies in one scale block

`BlockGridChoice.chosenGrid g s₀ F L` places the first node at the cutoff `n₀ = 2 ^ (e M)` of the
scale block of index `M = D + L + 1`, where `e = 62501 + 214 (j + 1)` is the exponent of the scale,
`j = g.nearOrder` the near order of `g`, and `D = 2 + ⌊2 F v / u⌋` the doubling budget of the demand
bound `F`. Its cap is `n₀ + 2 ^ D`, so its windows span the additive range `2 ^ D` above `n₀`. The
continuation needs the multiplicative range: the window `[n₀, 2 ^ D n₀]`. A block spans `e`
doublings, and `e` is fixed by `j`; for a fixed `j` it is smaller than `D` once the demand is large.

This module chooses the near order from the doubling budget, so that the block is long enough.

## The choice (programs of the datum)

* the near order `j = ⌊D / 214⌋` (`nearChoice g F`), so that `D < 214 (j + 1)` and the exponent
  satisfies `e = 62501 + 214 (j + 1) ≥ D + 2` (`exponent_room`);
* `orderGrid g F`: `g` with this near order. Nothing else changes; in particular the doubling budget
  `D` reads only the shift `u/v` of the grid, so `D` of `orderGrid g F` is `D` of `g` (`budget_order`,
  by `rfl`): there is no circularity between `j` and `D`;
* the block floor `L = blockFloor (orderGrid g F) s₀ = cutoffWithPlaces s₀ (j + 1)` (`oneFloor`), the
  cutoff floor of the cofinal near bound at the order `j + 1`, and the block index
  `M = D + L + 1 ≥ L + 1`;
* the representative `n₀ = 2 ^ (e M)` (`oneRep`) and the offset, the clocks and the centres of
  `chosenGrid (orderGrid g F) s₀ F L`;
* the cap `n₀ + 2 ^ D n₀` (`oneCap`), in place of `n₀ + 2 ^ D` (`oneGrid`), and its block grid
  `oneFrozen g s₀ F` at `n₀`;
* the window of `N = 2 ^ D · n₀ · b` nodes (`oneWindow`), `b = 2 ^ c` the dyadic denominator: its
  node cutoffs run from `n₀` to `n₀ + 2 ^ D n₀`.

## Results (arbitrary terms, arbitrary context)

* `exponent_room`: `D + 2 ≤ e`;
* `first_cutoff`: the first node cutoff is `n₀`;
* `window_cutoff`: the cutoff after the last node of the window is `n₀ + 2 ^ D n₀`;
* `one_low`, `one_high`: the two block guards of `NearRowsBlockGrid.near_rows_of_block`, the first
  node cutoff is at least the block start `2 ^ (e M)` and the cutoff after the last node is below the
  block end `2 ^ (e (M + 1))`, from `(1 + 2 ^ D) < 2 ^ (D + 2) ≤ 2 ^ e`;
* `one_cap`: the cutoff after the last node is at most the cap.

Not proved here: nothing is assumed. The order `j + 1` at which the near bound is used grows with
the demand: the scalar inequality of the cofinal estimate is needed at this order (`OneBlockRows`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneBlockChoice

open_ipra
open LeanProofs.IPRA.Analysis
open ActualScheduleFamily (baseDoublings)
open BlockGridChoice
  (blockNumber block_number_at chosenClock chosenGrid chosen_low doublingBudget doubling_budget_at
    exponent_positive first_cutoff_eq frozenGrid high_eq offset_at representative representative_at
    representative_eq scaleExponent)
open BlockNodesGuard (blockFloor)
open NearRowsBlockGrid (blockGrid blockHigh blockLow blockOrder)
open PrimeRemainderCofinalNearScale (nearExponent)
open PrimeRemainderDyadicLaplaceQuadrature (Grid integerCutoff nodeDen)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The programs -/

/-- **The near order chosen from the doubling budget**: `j = ⌊D / 214⌋`. -/
def nearChoice (g : Grid) (F : PTm 1) : PTm 1 := quo (doublingBudget g F) (num 214)

/-- `g` with the near order `nearChoice g F`. -/
def orderGrid (g : Grid) (F : PTm 1) : Grid := { g with nearOrder := nearChoice g F }

/-- The block floor: the cutoff floor of the cofinal near bound at the order `j + 1`. -/
abbrev oneFloor (g : Grid) (s₀ : Inputs) (F : PTm 1) : PTm 1 := blockFloor (orderGrid g F) s₀

/-- The block index `M = D + L + 1`. -/
abbrev oneNumber (g : Grid) (s₀ : Inputs) (F : PTm 1) : PTm 1 :=
  blockNumber (orderGrid g F) F (oneFloor g s₀ F)

/-- The representative `n₀ = 2 ^ (e M)`, the first node cutoff. -/
abbrev oneRep (g : Grid) (s₀ : Inputs) (F : PTm 1) : PTm 1 :=
  representative (orderGrid g F) F (oneFloor g s₀ F)

/-- The dyadic clock `c` of the grid. -/
abbrev oneClock (g : Grid) (s₀ : Inputs) (F : PTm 1) : PTm 1 :=
  chosenClock (orderGrid g F) s₀ F (oneFloor g s₀ F)

/-- The grid of `BlockGridChoice` for the chosen near order and block floor. -/
abbrev oneChosen (g : Grid) (s₀ : Inputs) (F : PTm 1) : Grid :=
  chosenGrid (orderGrid g F) s₀ F (oneFloor g s₀ F)

/-- **The cap** `n₀ + 2 ^ D n₀`. -/
def oneCap (g : Grid) (s₀ : Inputs) (F : PTm 1) : PTm 1 :=
  oneRep g s₀ F+pw two (doublingBudget (orderGrid g F) F)*oneRep g s₀ F

/-- **The grid**: `oneChosen g s₀ F` with the cap `oneCap g s₀ F`. -/
def oneGrid (g : Grid) (s₀ : Inputs) (F : PTm 1) : Grid :=
  { oneChosen g s₀ F with source := { (oneChosen g s₀ F).source with cutoff := oneCap g s₀ F } }

/-- Its block grid at the representative `n₀`. -/
abbrev oneFrozen (g : Grid) (s₀ : Inputs) (F : PTm 1) : Grid := blockGrid (oneGrid g s₀ F) s₀ (oneRep g s₀ F)

/-- **The window** of `2 ^ D · n₀ · b` nodes. -/
def oneWindow (g : Grid) (s₀ : Inputs) (F : PTm 1) (x : PTm n) : PTm n :=
  pw two (baseDoublings (orderGrid g F) (scalarAt F x) x)*(scalarAt (oneRep g s₀ F) x*nodeDen (oneFrozen g s₀ F) x)

/-! ### Identities of programs -/

/-- The doubling budget does not read the near order. -/
theorem budget_order (g : Grid) (F : PTm 1) (A x : PTm n) :
    baseDoublings (orderGrid g F) A x = baseDoublings g A x := rfl

/-- The node cutoffs of `oneFrozen` are those of the frozen grid of `BlockGridChoice`. -/
theorem cutoff_frozen (g : Grid) (s₀ : Inputs) (F : PTm 1) (i x : PTm n) :
    integerCutoff (oneFrozen g s₀ F) i x =
      integerCutoff (frozenGrid (orderGrid g F) s₀ F (oneFloor g s₀ F)) i x := rfl

theorem choice_at (g : Grid) (F : PTm 1) (x : PTm n) :
    scalarAt (nearChoice g F) x = quo (baseDoublings (orderGrid g F) (scalarAt F x) x) (num 214) := by
  have h := doubling_budget_at g F x
  simp only [nearChoice, scalarAt, subst_ap2, PTm.subst_num] at h ⊢
  rw [h]; rfl

theorem exponent_at (g : Grid) (F : PTm 1) (x : PTm n) :
    scalarAt (scaleExponent (orderGrid g F)) x =
      num 62501+num 214*succ (quo (baseDoublings (orderGrid g F) (scalarAt F x) x) (num 214)) := by
  have read : scalarAt (scaleExponent (orderGrid g F)) x =
      num 62501+num 214*scalarAt (succ (orderGrid g F).nearOrder) x := by
    simp [scaleExponent, scalarAt, nearExponent, PTm.subst_num]
  rw [read, ← choice_at]; rfl

theorem cap_at (g : Grid) (s₀ : Inputs) (F : PTm 1) (x : PTm n) :
    scalarAt (oneFrozen g s₀ F).source.cutoff x =
      scalarAt (oneRep g s₀ F) x+pw two (baseDoublings (orderGrid g F) (scalarAt F x) x)*scalarAt (oneRep g s₀ F) x := by
  rw [← doubling_budget_at]
  show scalarAt (oneRep g s₀ F+pw two (doublingBudget (orderGrid g F) F)*oneRep g s₀ F) x = _
  simp only [scalarAt, PTm.subst_add, PTm.subst_mul, subst_ap2, PTm.subst_succ, PTm.subst_zero]

/-! ### The exponent of the scale pays the doubling budget -/

/-- **`D + 2 ≤ e`.** -/
theorem exponent_room (g : Grid) (F : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (succ (succ (baseDoublings (orderGrid g F) (scalarAt F x) x)))
      (scalarAt (scaleExponent (orderGrid g F)) x) := by
  rw [exponent_at]
  have h : Γ ⊢[PRAAx] le (succ (baseDoublings (orderGrid g F) (scalarAt F x) x))
      (num 214*succ (quo (baseDoublings (orderGrid g F) (scalarAt F x) x) (num 214))) :=
    Division.lt_mul_succ_quo (c := num 213) (.eqRefl _)
  ipra_le 62500+sl h

/-! ### The node cutoffs -/

theorem rep_two (g : Grid) (s₀ : Inputs) (F : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le two (scalarAt (oneRep g s₀ F) x) := by
  show Γ ⊢[PRAAx] le two (scalarAt (representative (orderGrid g F) F (oneFloor g s₀ F)) x)
  rw [representative_at]
  exact le_base_pw (Common.one_le_mul _ _ (exponent_positive _ x)
    (by rw [block_number_at]; exact Common.one_le_succ _))

/-- **The first node cutoff is `n₀`.** -/
theorem first_cutoff (g : Grid) (s₀ : Inputs) (F : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] integerCutoff (oneFrozen g s₀ F) zero x ≐ scalarAt (oneRep g s₀ F) x := by
  rw [cutoff_frozen]; exact first_cutoff_eq _ s₀ F _ x

/-- **The cutoff after the last node of the window is `n₀ + 2 ^ D n₀`.** -/
theorem window_cutoff (g : Grid) (s₀ : Inputs) (F : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] integerCutoff (oneFrozen g s₀ F) (oneWindow g s₀ F x) x ≐
      scalarAt (oneRep g s₀ F) x+pw two (baseDoublings (orderGrid g F) (scalarAt F x) x)*scalarAt (oneRep g s₀ F) x := by
  let b : PTm n := pw two (scalarAt (oneClock g s₀ F) x)
  let N := scalarAt (oneRep g s₀ F) x
  let X := pw two (baseDoublings (orderGrid g F) (scalarAt F x) x)
  have big : Γ ⊢[PRAAx] le two N := rep_two g s₀ F x
  show Γ ⊢[PRAAx] succ (quo (b+(scalarAt (frozenGrid (orderGrid g F) s₀ F (oneFloor g s₀ F)).offset x+
    X*(N*b))) b) ≐ N+X*N
  rw [offset_at]
  have q := Division.quo_eq_mul (Common.pos_of_one_le (pw_one_le Common.one_le_two _ : Γ ⊢[PRAAx] le one b))
    (by ipra_ring : Γ ⊢[PRAAx] b+(b*monus N two+X*(N*b)) ≐ b*(succ (monus N two)+X*N))
  exact (congrSucc q).eqTrans ((by ipra_ring : Γ ⊢[PRAAx] succ (succ (monus N two)+X*N) ≐
    (two+monus N two)+X*N).eqTrans (congrAdd (eq_add_of_le big).eqSymm (.eqRefl _)))

/-! ### The guards of `near_rows_of_block` -/

/-- **The guard `low`.** -/
theorem one_low (g : Grid) (s₀ : Inputs) (F : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (blockLow (oneGrid g s₀ F) (oneRep g s₀ F) x) (integerCutoff (oneFrozen g s₀ F) zero x) :=
  chosen_low (orderGrid g F) s₀ F (oneFloor g s₀ F) x

/-- **The guard `high`**: `n₀ + 2 ^ D n₀ < 2 ^ (e (M + 1))`. -/
theorem one_high (g : Grid) (s₀ : Inputs) (F : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] lt (integerCutoff (oneFrozen g s₀ F) (oneWindow g s₀ F x) x)
      (blockHigh (oneGrid g s₀ F) (oneRep g s₀ F) x) := by
  let D := baseDoublings (orderGrid g F) (scalarAt F x) x
  let e := scalarAt (scaleExponent (orderGrid g F)) x
  let M := scalarAt (oneNumber g s₀ F) x
  let X := pw two D
  let A := pw two (e*M)
  have hi : Γ ⊢[PRAAx] blockHigh (oneGrid g s₀ F) (oneRep g s₀ F) x ≐ pw two (e*succ M) :=
    high_eq (orderGrid g F) s₀ F (oneFloor g s₀ F) x
  have hN : Γ ⊢[PRAAx] scalarAt (oneRep g s₀ F) x ≐ A := representative_eq _ F _ x
  have split : Γ ⊢[PRAAx] pw two (e*succ M) ≐ A*pw two e :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] e*succ M ≐ e*M+e) (.eqRefl two)).eqTrans (pw_add two _ _)
  have h4 : Γ ⊢[PRAAx] le (pw two (succ (succ D))) (pw two e) :=
    pw_le_pw_exp Common.one_le_two (exponent_room g F x)
  have p4 : Γ ⊢[PRAAx] pw two (succ (succ D)) ≐ (X*two)*two :=
    (pw_succ two _).eqTrans (congrMul (pw_succ two D) (.eqRefl two))
  have hX : Γ ⊢[PRAAx] le one X := pw_one_le Common.one_le_two _
  have small : Γ ⊢[PRAAx] le (succ (one+X)) (pw two e) := by
    ipra_le sl h4+3*sl hX+1 with natEq p4
  have hA : Γ ⊢[PRAAx] le (succ zero) A := pw_one_le Common.one_le_two _
  have prod : Γ ⊢[PRAAx] lt (A*(one+X)) (A*pw two e) := Order.mul_lt_mul_left hA small
  have e1 : Γ ⊢[PRAAx] A*(one+X) ≐ integerCutoff (oneFrozen g s₀ F) (oneWindow g s₀ F x) x :=
    ((by ipra_ring : Γ ⊢[PRAAx] A*(one+X) ≐ A+X*A).eqTrans
      (congrAdd hN.eqSymm (congrMul (.eqRefl X) hN.eqSymm))).eqTrans (window_cutoff g s₀ F x).eqSymm
  exact lt_congr e1 (split.eqSymm.eqTrans hi.eqSymm) prod

/-- **The cap**: the cutoff after the last node of the window is at most the cap `n₀ + 2 ^ D n₀`. -/
theorem one_cap (g : Grid) (s₀ : Inputs) (F : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (integerCutoff (oneFrozen g s₀ F) (oneWindow g s₀ F x) x)
      (scalarAt (oneFrozen g s₀ F).source.cutoff x) := by
  rw [cap_at]
  exact le_congr (window_cutoff g s₀ F x).eqSymm (.eqRefl _) (le_refl _)

#print axioms exponent_room
#print axioms window_cutoff
#print axioms one_low
#print axioms one_high
#print axioms one_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneBlockChoice
