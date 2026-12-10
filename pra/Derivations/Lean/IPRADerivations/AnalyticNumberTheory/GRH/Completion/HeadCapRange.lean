import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadCapNumerator

/-!
# The node range of the head of the continuation and the cap of its remainder density

Notation of `HeadGermNodes`: the base grid `g` (dyadic clock `v`, `b = 2^v`), the configuration
`s₀`, `L = blockFloor g s₀` the cutoff floor of the cofinal near bound, the head grid
`Hg = headGrid g s₀ c T P` (offset `0`: nodes `a_i = b + i`), the node count of the head
`headCount g s₀ = b·L`, the anchor exponent `r = nodeExp g s₀` (`2^r ≤ L + 1 ≤ 2·2^r`), the integer
cutoffs `k_i = ⌊a_i/b⌋ + 1` and the remainder part `ρ⁻_i` of the node-source density.

## Results (arbitrary terms, arbitrary context)

For a node `i < b·L` of the head:

* `head_node_num`: `a_i = b + i`;
* `head_node_lt`: `a_i < b·(L + 1)`;
* `head_cutoff_le`: `k_i ≤ L + 1`;
* `floor_dyadic`: `L + 1 ≤ 2^(r+1)`;
* `head_cutoff_dyadic`: `k_i ≤ 2^(r+1)`;
* `head_node_range`: `a_i ≤ 2^(r+1)·b`;
* `headCap g s₀ x = 2·(r + 1) + 8 + C(x)` (`HeadCapNumerator.remainderCap` at `Lk = r + 1`,
  `C(x) = NodeJoinCap.centreCap s₀ x`): the constant `Cm` of the head;
* `head_remainder_cap`: **`|ρ⁻_i| ≤ a_i·(2·(r + 1) + 8 + C(x))/b`** at every node `i < b·L` of the
  head, from the source guard `srcF`, the clock floor `v(x) ≤ logMin(s₀)(x)` and
  `L + 1 ≤ externalCutoff(s₀)(x)`.

Not proved here: nothing beyond the displayed hypotheses. The hypothesis
`L(x) + 1 ≤ externalCutoff(s₀)(x)` is a lower bound of a free field of the configuration `s₀` at the
datum (`HeadCapHorizon`): it makes the factorial horizon of the moving configuration pay the cutoffs
`k ≤ L + 1` of the head; the tree does not supply it.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadCapRange

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (bounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen integerCutoff)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open BlockNodesGuard (blockFloor)
open NodeJoinGrid (nodeExp node_exp_at dyadic_anchor)
open HeadGermNodes (headGrid headCount head_count_at remainderDensity)
open HeadCapNumerator (remainderCap subst_remainderCap node_remainder_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The nodes of the head -/

/-- The nodes of the head grid are `b + i`. -/
theorem head_node_num (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] nodeNum (headGrid g s₀ c T P) i x ≐ nodeDen g x+i := by
  show Γ ⊢[PRAAx] nodeDen g x+(scalarAt (zero : PTm 1) x+i) ≐ _
  rw [show scalarAt (zero : PTm 1) x = zero from PTm.subst_zero _]
  exact congrAdd (.eqRefl _) (zero_add _)

/-- **Every node of the head lies below `b·(L + 1)`.** -/
theorem head_node_lt (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (scalarAt (headCount g s₀) x)) :
    Γ ⊢[PRAAx] lt (nodeNum (headGrid g s₀ c T P) i x)
      (nodeDen g x*succ (scalarAt (blockFloor g s₀) x)) := by
  have hi' : Γ ⊢[PRAAx] le (succ i) (nodeDen g x*scalarAt (blockFloor g s₀) x) :=
    le_congr (.eqRefl _) (head_count_at g s₀ x) hi
  exact le_congr
    ((add_succ _ _).eqTrans (congrSucc (head_node_num g s₀ c T P i x).eqSymm))
    (by ipra_ring) (add_le_add_left (nodeDen g x) hi')

/-- **The cutoffs of the head are at most `L + 1`.** -/
theorem head_cutoff_le (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (scalarAt (headCount g s₀) x)) :
    Γ ⊢[PRAAx] le (integerCutoff (headGrid g s₀ c T P) i x) (succ (scalarAt (blockFloor g s₀) x)) :=
  Division.quo_lt_of_lt_mul
    (RationalIntegerNormalization.positive_form (unit_positive (scalarAt g.gridClock x)))
    (head_node_lt g s₀ c T P i x hi)

/-- `L + 1 ≤ 2^(r+1)` for the anchor exponent `r`. -/
theorem floor_dyadic (g : Grid) (s₀ : Inputs) (x : PTm n) :
    Γ ⊢[PRAAx] le (succ (scalarAt (blockFloor g s₀) x)) (pw two (succ (scalarAt (nodeExp g s₀) x))) := by
  have da := dyadic_anchor (Γ := Γ) (succ (scalarAt (blockFloor g s₀) x)) (Common.one_le_succ _)
  rw [← node_exp_at g s₀ x] at da
  exact le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (pw_succ two _).eqSymm) da.andE₂

/-- **The cutoffs of the head are at most `2^(r+1)`.** -/
theorem head_cutoff_dyadic (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (scalarAt (headCount g s₀) x)) :
    Γ ⊢[PRAAx] le (integerCutoff (headGrid g s₀ c T P) i x)
      (pw two (succ (scalarAt (nodeExp g s₀) x))) :=
  le_trans (head_cutoff_le g s₀ c T P i x hi) (floor_dyadic g s₀ x)

/-- **The node range of the head**: `a_i ≤ 2^(r+1)·b`. -/
theorem head_node_range (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (scalarAt (headCount g s₀) x)) :
    Γ ⊢[PRAAx] le (nodeNum (headGrid g s₀ c T P) i x)
      (pw two (succ (scalarAt (nodeExp g s₀) x))*nodeDen g x) :=
  le_trans (le_of_lt (head_node_lt g s₀ c T P i x hi))
    (le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left (nodeDen g x) (floor_dyadic g s₀ x)))

/-! ### The remainder part of the density on the head -/

/-- **The constant of the head**: `Cm = 2·(r + 1) + 8 + C(x)`. -/
def headCap (g : Grid) (s₀ : Inputs) (x : PTm n) : PTm n :=
  remainderCap s₀ (succ (scalarAt (nodeExp g s₀) x)) x
ipra_subst headCap [subst_remainderCap, SignedGammaWindowSelection.Grid.subst_scalarAt]

/-- **The cap of the remainder part of the node-source density on the head**:
`|ρ⁻_i| ≤ a_i·(2·(r + 1) + 8 + C(x))/b` at every node `i < b·L`. -/
theorem head_remainder_cap (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hExt : Γ ⊢[PRAAx] le (succ (scalarAt (blockFloor g s₀) x)) (scalarAt s₀.externalCutoff x))
    (hi : Γ ⊢[PRAAx] lt i (scalarAt (headCount g s₀) x)) :
    Γ ⊢[PRAAx] bounded
      (remainderDensity (headGrid g s₀ c T P) (liftInputs s₀) (lift (blockOrder (headGrid g s₀ c T P))) i x)
      (nodeNum (headGrid g s₀ c T P) i x*headCap g s₀ x) (nodeDen g x) :=
  node_remainder_cap (headGrid g s₀ c T P) s₀ i x (succ (scalarAt (nodeExp g s₀) x)) srcF clock
    (le_trans (head_cutoff_le g s₀ c T P i x hi) hExt) (head_cutoff_dyadic g s₀ c T P i x hi)

#print axioms head_node_num
#print axioms head_node_lt
#print axioms head_cutoff_le
#print axioms floor_dyadic
#print axioms head_cutoff_dyadic
#print axioms head_node_range
#print axioms head_remainder_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadCapRange
