import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsBlockGrid

/-!
# The block guards of a window of dyadic length

`NearRowsBlockGrid.near_rows_of_block` derives the near rows of the block grid
`blockGrid g₀ s₀ n₀` on a window of `N` nodes from the hypotheses of the cofinal near bound and
three conditions on the window: the cap `k_N ≤ cutoff(x)`, the block guard
`low : 2 ^ (e J) ≤ k_0` and the block guard `high : k_N < 2 ^ (e (J + 1))`, where
`k_i = ⌊(b + offset + i) / b⌋ + 1` is the cutoff of the node `i`, `b = 2 ^ gridClock(x)`,
`e = 62501 + 214 (nearOrder + 1)` and `J = ⌊blog n₀(x) / e⌋`.

The nodes are equally spaced: a window of `w · b` nodes ends at the cutoff `k_0 + w`
(`last_cutoff`). The windows of the staged continuation have `w = 2 ^ d` with `d` the number of
doublings (`BlockCoverFloor.firstWindow`). For such a window this module reduces the cap and the
guard `high` to arithmetic of the base data:

* `last_cutoff`: `integerCutoff g (w · b) x = integerCutoff g 0 x + w`;
* `last_below`: `k_0 + w < H` from `2 k_0 < H` and `2 w ≤ H`;
* `block_high`: the guard `high` for the window `2 ^ d · b` from

    `startRoom : 2 · k_0 < 2 ^ (e (J + 1))`      (the first node cutoff lies in the lower half
                                                  of the range below the block end),
    `demandRoom : d + 1 ≤ e · (J + 1)`           (the window has fewer doublings than the
                                                  exponent of the block end);

* `room_of_small`: `demandRoom` holds in every block when `d + 1 ≤ 62501`, because `e ≥ 62501`;
* `first_cutoff_low`: for the representative `n₀ = firstCutoff g₀`, the program of the first node
  cutoff, the guard `low` holds with no hypothesis;
* `block_window_near`: `nearRows (blockGrid g₀ s₀ n₀) (2 ^ d · b) x` from the hypotheses of the
  cofinal near bound under a guard `Q`, the guard at the nodes, the cap `k_0 + 2 ^ d ≤ cutoff(x)`,
  `low`, `startRoom` and `demandRoom`.

Not proved here: the hypotheses of the cofinal near bound (two source guards, the cutoff floor,
`1 ≤ M`, the scalar inequality `scalarAtCutoff`) and their guard at the nodes; the cap; `low` for a
representative other than `firstCutoff g₀`; `startRoom`; and `demandRoom` when `d + 1 > 62501`.
`startRoom` is a condition on the offset of the grid relative to the scale blocks and does not
follow from the other data: a first node cutoff in the upper half of the range below the block end
leaves no room for a window of any length `2 ^ d ≥ k_0`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockCoverGuard

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit_positive)
open NearRowsBlockGrid
  (blockExponent blockGrid blockHigh blockIndex blockLow blockOrder lift liftInputs
    near_rows_of_block representative_in_block)
open NearRowsCofinal (cutoffCoordinate guardRows scalarAtCutoff)
open NearRowsNodes (subst_integerCutoff)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (nearExponent)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderDyadicLaplaceQuadrature (Grid integerCutoff nearRows nodeDen nodeNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The last cutoff of a window of `w · b` nodes -/

private theorem node_rearrange (b o w : PTm n) : Γ ⊢[PRAAx] b+(o+w*b) ≐ b+(o+zero)+b*w := by
  ipra_ring

private theorem succ_add_right (a c : PTm n) : Γ ⊢[PRAAx] succ (a+c) ≐ succ a+c := by
  ipra_ring

private theorem double_succ (a w : PTm n) :
    Γ ⊢[PRAAx] succ (two*a)+two*w ≐ succ (two*(a+w)) := by
  ipra_ring

private theorem double (h : PTm n) : Γ ⊢[PRAAx] h+h ≐ two*h := by
  ipra_ring

/-- The nodes are equally spaced: the node `w · b` has the cutoff of the node zero plus `w`. -/
theorem last_cutoff (g : Grid) (w x : PTm n) :
    Γ ⊢[PRAAx] integerCutoff g (w*nodeDen g x) x ≐ integerCutoff g zero x+w := by
  have hb : Γ ⊢[PRAAx] nodeDen g x ≐ succ (pred (nodeDen g x)) :=
    Common.pos_of_one_le (unit_positive (scalarAt g.gridClock x))
  have moved : Γ ⊢[PRAAx]
      quo (nodeDen g x+(scalarAt g.offset x+zero)+nodeDen g x*w) (nodeDen g x) ≐
        quo (nodeDen g x+(scalarAt g.offset x+zero)) (nodeDen g x)+w :=
    (Division.div_mod_add_mul hb).andE₁
  have numer : Γ ⊢[PRAAx] nodeNum g (w*nodeDen g x) x ≐
      nodeDen g x+(scalarAt g.offset x+zero)+nodeDen g x*w :=
    node_rearrange (nodeDen g x) (scalarAt g.offset x) w
  have cutoff : Γ ⊢[PRAAx] integerCutoff g (w*nodeDen g x) x ≐
      succ (quo (nodeDen g x+(scalarAt g.offset x+zero)) (nodeDen g x)+w) :=
    congrSucc ((congrAp2 quoF numer (.eqRefl (nodeDen g x))).eqTrans moved)
  have first : Γ ⊢[PRAAx]
      succ (quo (nodeDen g x+(scalarAt g.offset x+zero)) (nodeDen g x)+w) ≐
        integerCutoff g zero x+w :=
    succ_add_right (quo (nodeDen g x+(scalarAt g.offset x+zero)) (nodeDen g x)) w
  exact cutoff.eqTrans first

/-- A window of `w · b` nodes ends below `H` when twice its first cutoff is below `H` and
`2 w ≤ H`. -/
theorem last_below (g : Grid) (w x H : PTm n)
    (start : Γ ⊢[PRAAx] lt (two*integerCutoff g zero x) H)
    (width : Γ ⊢[PRAAx] le (two*w) H) :
    Γ ⊢[PRAAx] lt (integerCutoff g (w*nodeDen g x) x) H := by
  have first : Γ ⊢[PRAAx] le (succ (two*integerCutoff g zero x)) H := start
  have total : Γ ⊢[PRAAx] le (succ (two*integerCutoff g zero x)+two*w) (H+H) :=
    add_le_add₂ first width
  have doubled : Γ ⊢[PRAAx] le (succ (two*(integerCutoff g zero x+w))) (two*H) :=
    le_congr (double_succ (integerCutoff g zero x) w) (double H) total
  have strict : Γ ⊢[PRAAx] lt (two*(integerCutoff g zero x+w)) (two*H) := doubled
  exact lt_congr (last_cutoff g w x).eqSymm (.eqRefl H) (Order.lt_of_mul_lt_mul_left strict)

/-! ### The block guards -/

/-- **The guard `high` of a window of `2 ^ d · b` nodes.** -/
theorem block_high (g₀ : Grid) (s₀ : Inputs) (n₀ : PTm 1) (d x : PTm n)
    (startRoom : Γ ⊢[PRAAx]
      lt (two*integerCutoff (blockGrid g₀ s₀ n₀) zero x) (blockHigh g₀ n₀ x))
    (demandRoom : Γ ⊢[PRAAx] le (succ d) (blockExponent g₀ x*succ (blockIndex g₀ n₀ x))) :
    Γ ⊢[PRAAx] lt
      (integerCutoff (blockGrid g₀ s₀ n₀) (pw two d*nodeDen (blockGrid g₀ s₀ n₀) x) x)
      (blockHigh g₀ n₀ x) := by
  have big : Γ ⊢[PRAAx] le (pw two (succ d))
      (pw two (blockExponent g₀ x*succ (blockIndex g₀ n₀ x))) :=
    pw_le_pw_exp Common.one_le_two demandRoom
  have high : Γ ⊢[PRAAx] le (pw two (succ d)) (blockHigh g₀ n₀ x) := big
  have width : Γ ⊢[PRAAx] le (two*pw two d) (blockHigh g₀ n₀ x) :=
    le_congr ((pw_succ two d).eqTrans (mul_comm _ _)) (.eqRefl _) high
  exact last_below (blockGrid g₀ s₀ n₀) (pw two d) x (blockHigh g₀ n₀ x) startRoom width

/-- The exponent of the scale is at least `62501`, so a window with at most `62500` doublings has
fewer doublings than the exponent of the end of every block. -/
theorem room_of_small (g₀ : Grid) (n₀ : PTm 1) (d x : PTm n)
    (small : Γ ⊢[PRAAx] le (succ d) (num 62501)) :
    Γ ⊢[PRAAx] le (succ d) (blockExponent g₀ x*succ (blockIndex g₀ n₀ x)) := by
  have read : blockExponent g₀ x = num 62501+num 214*scalarAt (blockOrder g₀) x := by
    simp [blockExponent, scalarAt, nearExponent, PTm.subst_num]
  have long : Γ ⊢[PRAAx] le (num 62501) (blockExponent g₀ x) := by
    rw [read]
    exact le_add_right _ _
  have index : Γ ⊢[PRAAx] le (blockExponent g₀ x)
      (blockExponent g₀ x*succ (blockIndex g₀ n₀ x)) :=
    le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left (blockExponent g₀ x) (Common.one_le_succ (blockIndex g₀ n₀ x)))
  exact le_trans small (le_trans long index)

/-- The program of the first node cutoff of the grid. -/
def firstCutoff (g₀ : Grid) : PTm 1 := integerCutoff g₀ zero (var 0)

theorem first_cutoff_at (g₀ : Grid) (x : PTm n) :
    scalarAt (firstCutoff g₀) x = integerCutoff g₀ zero x := by
  simp only [firstCutoff, scalarAt, subst_integerCutoff, PTm.subst_zero, Syn.subst_var]

/-- **The guard `low` for the block of the first node cutoff.** -/
theorem first_cutoff_low (g₀ : Grid) (s₀ : Inputs) (x : PTm n) :
    Γ ⊢[PRAAx] le (blockLow g₀ (firstCutoff g₀) x)
      (integerCutoff (blockGrid g₀ s₀ (firstCutoff g₀)) zero x) := by
  have positive : Γ ⊢[PRAAx] le one (scalarAt (firstCutoff g₀) x) := by
    rw [first_cutoff_at]
    exact Common.one_le_succ _
  have inBlock : Γ ⊢[PRAAx] le (blockLow g₀ (firstCutoff g₀) x) (scalarAt (firstCutoff g₀) x) :=
    (representative_in_block g₀ (firstCutoff g₀) x positive).andE₁
  rw [first_cutoff_at] at inBlock
  exact inBlock

/-! ### The near rows of a window of dyadic length inside one block -/

/-- **The near rows of the block grid on the window `2 ^ d · b`.** The hypotheses of the cofinal
near bound under a guard `Q`, the guard at the nodes, the cap at the last cutoff `k_0 + 2 ^ d`, and
the three block conditions `low`, `startRoom`, `demandRoom`. -/
theorem block_window_near (g₀ : Grid) (s₀ : Inputs) (n₀ M : PTm 1) (Q : Fm PTm 1)
    (srcF : [Q] ⊢[PRAAx] source (liftInputs s₀).leftModulus (liftInputs s₀).twist)
    (srcG : [Q] ⊢[PRAAx] source (liftInputs s₀).rightModulus (liftInputs s₀).twist)
    (large : [Q] ⊢[PRAAx]
      le (cutoffWithPlaces (liftInputs s₀) (lift (blockOrder g₀))) cutoffCoordinate)
    (hM : [Q] ⊢[PRAAx] le one M)
    (scalar : [Q] ⊢[PRAAx] scalarAtCutoff (liftInputs s₀) (lift (blockOrder g₀)) M)
    (d x : PTm n)
    (cutoffCap : Γ ⊢[PRAAx] le (integerCutoff (blockGrid g₀ s₀ n₀) zero x+pw two d)
      (scalarAt (blockGrid g₀ s₀ n₀).source.cutoff x))
    (guard : Γ ⊢[PRAAx] guardRows (blockGrid g₀ s₀ n₀) Q
      (pw two d*nodeDen (blockGrid g₀ s₀ n₀) x) x)
    (low : Γ ⊢[PRAAx] le (blockLow g₀ n₀ x) (integerCutoff (blockGrid g₀ s₀ n₀) zero x))
    (startRoom : Γ ⊢[PRAAx]
      lt (two*integerCutoff (blockGrid g₀ s₀ n₀) zero x) (blockHigh g₀ n₀ x))
    (demandRoom : Γ ⊢[PRAAx] le (succ d) (blockExponent g₀ x*succ (blockIndex g₀ n₀ x))) :
    Γ ⊢[PRAAx] nearRows (blockGrid g₀ s₀ n₀) (pw two d*nodeDen (blockGrid g₀ s₀ n₀) x) x := by
  have cap : Γ ⊢[PRAAx]
      le (integerCutoff (blockGrid g₀ s₀ n₀) (pw two d*nodeDen (blockGrid g₀ s₀ n₀) x) x)
        (scalarAt (blockGrid g₀ s₀ n₀).source.cutoff x) :=
    le_congr (last_cutoff (blockGrid g₀ s₀ n₀) (pw two d) x).eqSymm (.eqRefl _) cutoffCap
  exact near_rows_of_block g₀ s₀ n₀ M Q srcF srcG large hM scalar
    (pw two d*nodeDen (blockGrid g₀ s₀ n₀) x) x cap guard low
    (block_high g₀ s₀ n₀ d x startRoom demandRoom)

#print axioms last_cutoff
#print axioms block_high
#print axioms room_of_small
#print axioms first_cutoff_low
#print axioms block_window_near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockCoverGuard
