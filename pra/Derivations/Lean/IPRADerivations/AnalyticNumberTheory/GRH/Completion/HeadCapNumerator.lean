import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadCapHorizon
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadCapCentre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityBoundHeadCap

/-!
# The numerator of the remainder part of the node-source density

Notation of `PositivityBoundHeadCap`: for a source `data` (cutoff field `cutoff`, mesh `M`, horizon
`H`), a rational cutoff `a/b`, an integer ceiling `k` (`a ≤ k·b`, `k ≤ cutoff(X)`) and a packed
input `X`,

  `P = fractionalPos data a b k X c₋ = φ(q)·(Σ + a·X!·c₋)`,   `Q = fractionalDen data a X = φ(q)·a·X!·F`,

`Σ = PrimeRemainderRationalCutoffMonotonicity.numerator (arithmeticCoefficient data) (k+1) a b X` the
numerator of the smoothed twisted prime sum at the cutoff `a/b`, `X! = cutoff(X)!`, `F = H(X)!`.
With `G` the integer smoothed numerator of `atCutoff data` at `(k, X)`:

  `k·k!·Σ ≤ a·X!·G`                                   (`smoothing_against_ceiling`),
  `G ≤ 2·k·k!·(logNum M F k + 4·F)`                   (`smoothed_numerator_le`, four horizon conditions),
  `logNum M F k = S(M·k, F) ∸ S(M, F) ≤ L·F`           for `k ≤ 2^L`, `1 ≤ M` (`harmonic_dyadic_upper`),

so `Σ ≤ a·X!·F·(2·L + 8)`, and with `c₋ ≤ F·C`:  `P ≤ Q·(2·L + 8 + C)`.

## Results (arbitrary terms, arbitrary context)

* `harmonic_log_cap`: `logNum M F k ≤ L·F` from `1 ≤ M` and `k ≤ 2^L`;
* `prime_sum_cap`: `Σ ≤ a·X!·F·(2·L + 8)` for any source `data`, from `k ≤ cutoff(X)`, `a ≤ k·b`,
  `k ≤ 2^L` and the four hypotheses of `smoothed_numerator_le` for `atCutoff data` at `(k, X)`;
* `numerator_cap`: `P ≤ Q·(2·L + 8 + C)` from the same and `c₋ ≤ F·C`;
* `moving_numerator_cap`: the same for the moving source `movingSource S t` and its negative centre
  `movingNeg S t` at a packed input `X`, with `C = cap(q(X), d(X), J(X))`: the horizon conditions are
  those of `HeadCapHorizon.cutoff_horizons` (from `1 ≤ k`, `k ≤ externalCutoff(S)(X)`), the centre
  bound is `HeadCapCentre.moving_neg_cap`;
* `remainderCap s₀ Lk x = 2·Lk + 8 + C(x)`, `C(x) = NodeJoinCap.centreCap s₀ x`: the constant `Cm`;
* `node_numerator_cap`: **the hypothesis `hP` of `PositivityBoundHeadCap.remainder_density_cap` at the
  node `i` of a grid `g` for the node source**, with `Cm = remainderCap s₀ Lk x`, from the source
  guard `srcF`, `k_i ≤ externalCutoff(s₀)(x)` and `k_i ≤ 2^Lk`;
* `node_remainder_cap`: **`|ρ⁻_i| ≤ a_i·(2·Lk + 8 + C(x))/b`** at every such node, from the same and
  the clock floor `v(x) ≤ logMin(s₀)(x)`.

Not proved here: nothing beyond the displayed hypotheses. Two of them are facts about the
configuration that the tree does not supply: `k_i ≤ externalCutoff(s₀)(x)` (`externalCutoff` is a free
field of the configuration, see `HeadCapHorizon`) and the dyadic bound `k_i ≤ 2^Lk` of the cutoff of
the node (for the head of the continuation it is derived in `HeadCapRange`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadCapNumerator

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (bounded)
open PrimeRemainderDyadicCutoffBound (right_cutoff_bounds)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen integerCutoff)
open PrimeRemainderFractionalCenteredBound (fractionalPos fractionalDen)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderHarmonicBound (SmoothingData logNum smoothedNumerator smoothed_numerator_le)
open PrimeRemainderRationalCutoffCeiling (smoothing_against_ceiling)
open PrimeRemainderRationalCutoffMonotonicity (numerator)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderCenterName (source)
open PrimeRemainderUniformCenterCap (cap)
open PrimeRemainderWindowIntegerSmoothing (atCutoff at_cutoff_field at_cutoff_value)
open SignedGammaWindowSelection.Grid (scalarAt)
open NearRowsCofinal (movingSource movingNeg)
open NearRowsBlockGrid (blockOrder lift liftInputs cutoff_coordinate_at)
open NodeSourceDensity (nodeInput)
open NodeSourceWindow (node_ready_at)
open NodeJoinCap (centreCap subst_centreCap)
open DensityUpperCap (harmonic_dyadic_upper)
open HeadGermNodes (remainderDensity)
open HeadCapHorizon (cutoff_horizons node_horizons)
open HeadCapCentre (moving_neg_cap node_neg_cap)
open PositivityBoundHeadCap (remainder_density_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The harmonic logarithm of a cutoff -/

/-- **The harmonic logarithm of `k ≤ 2^L` on the mesh `M` is at most `L`** (times `F`). -/
theorem harmonic_log_cap (M F k L : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hk : Γ ⊢[PRAAx] le k (pw two L)) : Γ ⊢[PRAAx] le (logNum M F k) (L*F) :=
  Order.monus_le_of_le_add
    (le_trans (S_mono F (le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left M hk)))
      (harmonic_dyadic_upper M F L hM))

/-! ### One source -/

/-- **The numerator of the smoothed prime sum at the cutoff `a/b`**: `Σ ≤ a·X!·F·(2·L + 8)`, from
the ceiling `k` (`a ≤ k·b`, `k ≤ cutoff(X)`, `k ≤ 2^L`) and the four hypotheses of
`smoothed_numerator_le` for `atCutoff data` at `(k, X)`. -/
theorem prime_sum_cap (data : SmoothingData) (a b k X L : PTm n)
    (hK : Γ ⊢[PRAAx] le k (scalarAt data.cutoff X)) (hCut : Γ ⊢[PRAAx] le a (k*b))
    (hL : Γ ⊢[PRAAx] le k (pw two L))
    (hor : Γ ⊢[PRAAx] le one (scalarAt (atCutoff data).cutoff (pairT k X)) ⋏
      le one (scalarAt (atCutoff data).mesh (pairT k X)) ⋏
      le (scalarAt (atCutoff data).mesh (pairT k X)*scalarAt (atCutoff data).cutoff (pairT k X))
        (scalarAt (atCutoff data).horizon (pairT k X)) ⋏
      le (scalarAt (atCutoff data).mesh (pairT k X)*
          pw two (two*(two*scalarAt (atCutoff data).cutoff (pairT k X))))
        (scalarAt (atCutoff data).horizon (pairT k X))) :
    Γ ⊢[PRAAx] le (numerator (arithmeticCoefficient data) (succ k) a b X)
      (a*fact (scalarAt data.cutoff X)*fact (scalarAt data.horizon X)*(two*L+num 8)) := by
  let y := pairT k X
  let g := atCutoff data
  let N := scalarAt g.cutoff y
  let M := scalarAt g.mesh y
  let F' := fact (scalarAt g.horizon y)
  let F := fact (scalarAt data.horizon X)
  let Xf := fact (scalarAt data.cutoff X)
  let G := smoothedNumerator g y
  have eN : Γ ⊢[PRAAx] N ≐ k := at_cutoff_value data k X
  have eF : Γ ⊢[PRAAx] F' ≐ F := congrAp2 factF (at_cutoff_field data.horizon k X) (.eqRefl zero)
  have hk1 : Γ ⊢[PRAAx] le one k := le_congr (.eqRefl one) eN hor.andE₁
  have stem : Γ ⊢[PRAAx] le G (two*N*fact N*(logNum M F' N+num 4*F')) :=
    smoothed_numerator_le g y hor.andE₁ hor.andE₂.andE₁ hor.andE₂.andE₂.andE₁ hor.andE₂.andE₂.andE₂
  have hlog : Γ ⊢[PRAAx] le (logNum M F' N) (L*F') :=
    harmonic_log_cap M F' N L hor.andE₂.andE₁ (le_congr eN.eqSymm (.eqRefl _) hL)
  have read : Γ ⊢[PRAAx] two*N*fact N*(L*F'+num 4*F') ≐ (k*fact k)*((two*L+num 8)*F) :=
    (congrMul (congrMul (congrMul (.eqRefl two) eN) (congrAp2 factF eN (.eqRefl zero)))
      (congrAdd (congrMul (.eqRefl L) eF) (congrMul (.eqRefl (num 4)) eF))).eqTrans (by ipra_ring)
  have hG : Γ ⊢[PRAAx] le G ((k*fact k)*((two*L+num 8)*F)) :=
    le_congr (.eqRefl _) read (le_trans stem (mul_le_mul_left _ (add_le_add_right _ hlog)))
  have prime : Γ ⊢[PRAAx] le ((k*fact k)*numerator (arithmeticCoefficient data) (succ k) a b X)
      ((a*Xf)*G) := smoothing_against_ceiling data a b k X hK hCut
  exact Common.mul_cancel_le
    (Common.one_le_mul _ _ hk1 (GammaEulerMesh.factorial_positive k))
    (le_congr (.eqRefl _) (by ipra_ring) (le_trans prime (mul_le_mul_left (a*Xf) hG)))

/-- **The numerator of the remainder part**: `P ≤ Q·(2·L + 8 + C)` from `prime_sum_cap` and the
centre bound `c₋ ≤ F·C`. -/
theorem numerator_cap (data : SmoothingData) (a b k X L cneg C : PTm n)
    (hK : Γ ⊢[PRAAx] le k (scalarAt data.cutoff X)) (hCut : Γ ⊢[PRAAx] le a (k*b))
    (hL : Γ ⊢[PRAAx] le k (pw two L))
    (hor : Γ ⊢[PRAAx] le one (scalarAt (atCutoff data).cutoff (pairT k X)) ⋏
      le one (scalarAt (atCutoff data).mesh (pairT k X)) ⋏
      le (scalarAt (atCutoff data).mesh (pairT k X)*scalarAt (atCutoff data).cutoff (pairT k X))
        (scalarAt (atCutoff data).horizon (pairT k X)) ⋏
      le (scalarAt (atCutoff data).mesh (pairT k X)*
          pw two (two*(two*scalarAt (atCutoff data).cutoff (pairT k X))))
        (scalarAt (atCutoff data).horizon (pairT k X)))
    (hneg : Γ ⊢[PRAAx] le cneg (fact (scalarAt data.horizon X)*C)) :
    Γ ⊢[PRAAx] le (fractionalPos data a b k X cneg) (fractionalDen data a X*(two*L+num 8+C)) := by
  have sum := add_le_add₂ (prime_sum_cap data a b k X L hK hCut hL hor)
    (mul_le_mul_left (a*fact (scalarAt data.cutoff X)) hneg)
  unfold fractionalPos fractionalDen
  exact le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (phi (scalarAt data.modulus X)) sum)

/-! ### The moving source -/

/-- **The numerator of the remainder part for the moving source at a packed input `X`**:
`P ≤ Q·(2·L + 8 + cap(q(X), d(X), J(X)))` at the ceiling `k` with `1 ≤ k`, `k ≤ cutoff(X)`,
`k ≤ externalCutoff(S)(X)`, `k ≤ 2^L`, `a ≤ k·b`. -/
theorem moving_numerator_cap (S : Inputs) (t : PTm 1) (a b k X L : PTm n)
    (h1 : Γ ⊢[PRAAx] le one k)
    (hK : Γ ⊢[PRAAx] le k (scalarAt (movingSource S t).cutoff X))
    (hExt : Γ ⊢[PRAAx] le k (scalarAt S.externalCutoff X))
    (hCut : Γ ⊢[PRAAx] le a (k*b)) (hL : Γ ⊢[PRAAx] le k (pw two L))
    (hSrc : Γ ⊢[PRAAx] source (scalarAt S.leftModulus X) (scalarAt S.twist X)) :
    Γ ⊢[PRAAx] le (fractionalPos (movingSource S t) a b k X (scalarAt (movingNeg S t) X))
      (fractionalDen (movingSource S t) a X*
        (two*L+num 8+cap (scalarAt S.leftModulus X) (scalarAt S.twist X) (scalarAt S.length X))) :=
  numerator_cap (movingSource S t) a b k X L _ _ hK hCut hL (cutoff_horizons S t k X h1 hExt)
    (moving_neg_cap S t X hSrc)

/-! ### A node -/

/-- **The constant of the remainder part**: `Cm = 2·Lk + 8 + C(x)`, `C(x)` the uniform centre cap of
the configuration `s₀`, `Lk` a dyadic exponent bounding the cutoff of the node. -/
def remainderCap (s₀ : Inputs) (Lk x : PTm n) : PTm n := two*Lk+num 8+centreCap s₀ x
ipra_subst remainderCap [subst_centreCap]

/-- **The numerator bound at a node** (the hypothesis `hP` of
`PositivityBoundHeadCap.remainder_density_cap`): `P_i ≤ Q_i·(2·Lk + 8 + C(x))` for the node source at
the node `i` of `g`, from `srcF`, `k_i ≤ externalCutoff(s₀)(x)` and `k_i ≤ 2^Lk`. -/
theorem node_numerator_cap (g : Grid) (s₀ : Inputs) (i x Lk : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (hExt : Γ ⊢[PRAAx] le (integerCutoff g i x) (scalarAt s₀.externalCutoff x))
    (hLk : Γ ⊢[PRAAx] le (integerCutoff g i x) (pw two Lk)) :
    Γ ⊢[PRAAx] le
      (fractionalPos (movingSource (liftInputs s₀) (lift (blockOrder g))) (nodeNum g i x) (nodeDen g x)
        (integerCutoff g i x) (nodeInput g i x)
        (scalarAt (movingNeg (liftInputs s₀) (lift (blockOrder g))) (nodeInput g i x)))
      (fractionalDen (movingSource (liftInputs s₀) (lift (blockOrder g))) (nodeNum g i x)
        (nodeInput g i x)*remainderCap s₀ Lk x) :=
  let k := integerCutoff g i x
  numerator_cap (movingSource (liftInputs s₀) (lift (blockOrder g))) (nodeNum g i x) (nodeDen g x) k
    (nodeInput g i x) Lk _ (centreCap s₀ x)
    (le_congr (.eqRefl k) (cutoff_coordinate_at k x).eqSymm (le_refl k))
    (right_cutoff_bounds (nodeNum g i x) (nodeDen g x) (unit_positive _)).andE₂.andE₁ hLk
    (node_horizons g s₀ i x hExt) (node_neg_cap g s₀ i x srcF)

/-- **The cap of the remainder part of the node-source density at a node**:
`|ρ⁻_i| ≤ a_i·(2·Lk + 8 + C(x))/b`, from the source guard, the clock floor,
`k_i ≤ externalCutoff(s₀)(x)` and `k_i ≤ 2^Lk`. -/
theorem node_remainder_cap (g : Grid) (s₀ : Inputs) (i x Lk : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hExt : Γ ⊢[PRAAx] le (integerCutoff g i x) (scalarAt s₀.externalCutoff x))
    (hLk : Γ ⊢[PRAAx] le (integerCutoff g i x) (pw two Lk)) :
    Γ ⊢[PRAAx] bounded (remainderDensity g (liftInputs s₀) (lift (blockOrder g)) i x)
      (nodeNum g i x*remainderCap s₀ Lk x) (nodeDen g x) :=
  remainder_density_cap g (liftInputs s₀) (lift (blockOrder g)) i x (remainderCap s₀ Lk x)
    (node_ready_at g s₀ i x clock srcF.andE₁) (node_numerator_cap g s₀ i x Lk srcF hExt hLk)

#print axioms harmonic_log_cap
#print axioms prime_sum_cap
#print axioms numerator_cap
#print axioms moving_numerator_cap
#print axioms node_numerator_cap
#print axioms node_remainder_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadCapNumerator
