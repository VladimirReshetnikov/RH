import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDyadicLaplaceQuadrature

/-!
# What the near rows of the dyadic Laplace quadrature assert

`PrimeRemainderDyadicLaplaceQuadrature.positive_grid` derives the positivity of the quadrature terms
from `sourceReady g x` and `nearRows g N x`. This module reads `nearRows` and reduces it to its
mathematical content.

Write `b = 2 ^ gridClock(x)` for the dyadic denominator of the grid `g` at the datum `x`. The node
`i` has numerator `a_i = b + offset(x) + i` and integer cutoff

  `k_i = ⌊a_i / b⌋ + 1`                                        (`integerCutoff g i x`),

so `k_0 = ⌊offset(x) / b⌋ + 2` and every integer between `k_0` and `k_{N-1}` is the cutoff of `b`
consecutive nodes. The grid stores ONE arithmetic source `g.source` (twist, modulus, harmonic mesh,
factorial horizon; its own cutoff field is only an upper cap), ONE pair of centre terms
`g.centerNeg`, `g.centerPos` and ONE order `g.nearOrder`. With `t = nearOrder(x) + 1`, and with
`D(k)`, `P(k)`, `M(k)` the denominator and the two signed numerators of the centred smoothed prime
remainder of that source at the integer cutoff `k` and those centres
(`PrimeRemainderHarmonicBound.remainderDen`, `remainderPos`, `remainderNeg` of
`atCutoff g.source` at the packed input `(k, x)`), the formula `nearRows g N x` says: for every
`i < N`,

  `k_i ≤ cutoff(x)`   and   `k_i ^ t · (P(k_i) ∸ M(k_i)) ^ (2t) ≤ D(k_i) ^ (2t) · k_i`.

The second conjunct is named `nearPower` here for an arbitrary source, cutoff, exponent, input and
centres, and `cutoffPower g k x` at the data of the grid and an arbitrary cutoff term `k`.

Proved, for arbitrary terms in an arbitrary context:

* `integer_cutoff_mono`: the node cutoff is monotone in the node index;
* `near_rows_of_node_rows`: `nearRows g N x` from the cap `k_N ≤ cutoff(x)` at the end of the window
  and the power bound at every node (`nodeRows g N x`);
* `node_rows_of_range`, `near_rows_of_range`: the same from the power bound at every integer cutoff
  `k` with `lo ≤ k ≤ hi` (`cutoffRange g lo hi x`), when `lo ≤ k_0` and `k_N ≤ hi`;
* `near_power_cutoff_congr`: the cutoff term of `nearPower` may be replaced by a provably equal one.

Not proved here: the power bound itself. `nodeRows` (or `cutoffRange`) and the cap are hypotheses.
The power bound is a statement about the single fixed source of the grid at many cutoffs; how the
cofinal near bound, which reconfigures its source with the cutoff, relates to it is the subject of
`NearRowsCofinal`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsNodes

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open PrimeRemainderDyadicCutoffBound (rightCutoff)
open PrimeRemainderDyadicLaplaceQuadrature (Grid integerCutoff nearAt nearRows nodeDen nodeNum)
open PrimeRemainderHarmonicBound
  (SmoothingData logNum remainderDen remainderNeg remainderPos smoothedNumerator)
open PrimeRemainderWindowIntegerSmoothing (atCutoff)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The power bound for an arbitrary source -/

/-- The near power bound `k ^ t · (P ∸ M) ^ (2t) ≤ D ^ (2t) · k` for the centred remainder of the
source `h` at the input `y` and the centre terms `cneg`, `cpos`. -/
def nearPower (h : SmoothingData) (k t y cneg cpos : PTm n) : Fm PTm n :=
  le (pw k t*pw (monus (remainderPos h y cneg) (remainderNeg h y cpos)) (two*t))
    (pw (remainderDen h y) (two*t)*k)

ipra_subst remainderDen [subst_scalarAt]
ipra_subst remainderPos [subst_scalarAt,smoothedNumerator]
ipra_subst remainderNeg [subst_scalarAt,logNum]
ipra_subst nearPower

/-- The cutoff term of the power bound may be replaced by an equal term. -/
theorem near_power_cutoff_congr (h : SmoothingData) (k k' t y cneg cpos : PTm n)
    (e : Γ ⊢[PRAAx] k ≐ k') (b : Γ ⊢[PRAAx] nearPower h k t y cneg cpos) :
    Γ ⊢[PRAAx] nearPower h k' t y cneg cpos :=
  le_congr (congrMul (congrAp2 powF (.eqRefl t) e) (.eqRefl _)) (congrMul (.eqRefl _) e) b

/-! ### The power bound at the data of a grid -/

/-- The near power bound of the grid `g` at an arbitrary integer cutoff `k`: the grid's source with
its cutoff replaced by `k`, the grid's two centre terms and the exponent `nearOrder + 1`. -/
def cutoffPower (g : Grid) (k x : PTm n) : Fm PTm n :=
  nearPower (atCutoff g.source) k (succ (scalarAt g.nearOrder x)) (pairT k x)
    (scalarAt g.centerNeg x) (scalarAt g.centerPos x)

ipra_subst cutoffPower [subst_scalarAt]
ipra_subst integerCutoff [nodeNum,nodeDen,rightCutoff,subst_scalarAt,subst_unit]

/-- The power bound at the cutoff of the node `i`. -/
def nodePower (g : Grid) (i x : PTm n) : Fm PTm n := cutoffPower g (integerCutoff g i x) x

/-- A near row is the cap on the node cutoff together with the power bound at that node. -/
theorem near_at_read (g : Grid) (i x : PTm n) :
    nearAt g i x = (le (integerCutoff g i x) (scalarAt g.source.cutoff x) ⋏ nodePower g i x) := rfl

/-- The power bound at every node of the window. -/
def nodeRows (g : Grid) (N x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ nodePower g (var 0) (Syn.shift x))

/-- The node cutoff is monotone in the node index. -/
theorem integer_cutoff_mono (g : Grid) (i j x : PTm n) (h : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] le (integerCutoff g i x) (integerCutoff g j x) :=
  Common.succ_le_succ (Division.quo_mono
    (Common.pos_of_one_le (unit_positive (scalarAt g.gridClock x)))
    (add_le_add_left _ (add_le_add_left _ h)))

/-- **Near rows from node rows.** The cap at the end of the window and the power bound at every
node give the near rows consumed by `positive_grid`. -/
theorem near_rows_of_node_rows (g : Grid) (N x : PTm n)
    (cap : Γ ⊢[PRAAx] le (integerCutoff g N x) (scalarAt g.source.cutoff x))
    (rows : Γ ⊢[PRAAx] nodeRows g N x) : Γ ⊢[PRAAx] nearRows g N x := by
  ipra_enter [hi] with [cap] using [subst_scalarAt]
  exact .andI (le_trans (integer_cutoff_mono g (var 0) (Syn.shift N) (Syn.shift x) (le_of_lt hi))
    cap) (rows.allOpen.wk.impE hi)

/-! ### The power bound on a range of integer cutoffs -/

/-- The near power bound of the grid at every integer cutoff `k` with `lo ≤ k ≤ hi`. -/
def cutoffRange (g : Grid) (lo hi x : PTm n) : Fm PTm n := .all
  (le (Syn.shift lo) (var 0) ⟶ le (var 0) (Syn.shift hi) ⟶ cutoffPower g (var 0) (Syn.shift x))

ipra_subst cutoffRange [Syn.shift_subst,Syn.subst_shift]

theorem cutoff_range_at (g : Grid) (lo hi x k : PTm n) (h : Γ ⊢[PRAAx] cutoffRange g lo hi x)
    (hl : Γ ⊢[PRAAx] le lo k) (hh : Γ ⊢[PRAAx] le k hi) : Γ ⊢[PRAAx] cutoffPower g k x := by
  ipra_elim h at k with [hl,hh] using [cutoffRange]

/-- The node cutoffs of a window lie between the first and the last one, so a bound on the whole
integer range gives the bound at every node. -/
theorem node_rows_of_range (g : Grid) (lo hi N x : PTm n)
    (low : Γ ⊢[PRAAx] le lo (integerCutoff g zero x))
    (high : Γ ⊢[PRAAx] le (integerCutoff g N x) hi)
    (range : Γ ⊢[PRAAx] cutoffRange g lo hi x) : Γ ⊢[PRAAx] nodeRows g N x := by
  ipra_enter [idx] with [low, high, range]
  exact cutoff_range_at g (Syn.shift lo) (Syn.shift hi) (Syn.shift x)
    (integerCutoff g (var 0) (Syn.shift x)) range
    (le_trans low (integer_cutoff_mono g zero (var 0) (Syn.shift x) (zero_le (var 0))))
    (le_trans (integer_cutoff_mono g (var 0) (Syn.shift N) (Syn.shift x) (le_of_lt idx)) high)

/-- **Near rows from an integer range.** If the fixed source of the grid satisfies the near power
bound at every integer cutoff between the first node cutoff and the last one, and the last one is
below the cap of the source, the near rows hold. -/
theorem near_rows_of_range (g : Grid) (lo hi N x : PTm n)
    (low : Γ ⊢[PRAAx] le lo (integerCutoff g zero x))
    (high : Γ ⊢[PRAAx] le (integerCutoff g N x) hi)
    (cap : Γ ⊢[PRAAx] le hi (scalarAt g.source.cutoff x))
    (range : Γ ⊢[PRAAx] cutoffRange g lo hi x) : Γ ⊢[PRAAx] nearRows g N x :=
  near_rows_of_node_rows g N x (le_trans high cap) (node_rows_of_range g lo hi N x low high range)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsNodes
