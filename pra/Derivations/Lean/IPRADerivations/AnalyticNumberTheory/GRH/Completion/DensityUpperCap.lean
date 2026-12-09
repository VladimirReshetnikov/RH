import IPRADerivations.AnalyticNumberTheory.GRH.Completion.JoinNoGoDensity

/-!
# An upper bound for the density of the dyadic quadrature

Notation of `PrimeRemainderDyadicLaplaceQuadrature` and `JoinNoGoDensity`: at the node
`a = n_i = b + o + i` over the dyadic denominator `b`, `y = a/b`, the density is

  `ρ_i = (a/b) · G/(D Q)`,   `G = (Q β + D N) ∸ D P`,

with the barrier `β/D ≤ 2` (`barrier_bounds`), the denominator `Q = φ(q) · a · X · F`
(`X = cutoff!`, `F = horizon!`) and the two signed parts of the fractional remainder
`R(y) = P/Q - N/Q`:

* `P/Q` is the smoothed (twisted) prime sum at `y` plus the stored negative centre `c₋/F`; it is
  nonnegative;
* `N/Q = ℓ/(φ(q) F) + c₊/F` with `ℓ = S(a m, F) - S(b m, F)` the factorial-cleared harmonic
  logarithm of `y` on the mesh `m` (`fractionalLog`) and `c₊` the stored positive centre.

So `ρ_i ≤ (a/b)(β/D + N/Q) ≤ (a/b)(2 + ℓ/F + c₊)`: an UPPER bound of the density needs only an upper
bound of the subtracted main term `N/Q`, i.e. of the logarithm, and NOT a lower bound of the prime
sum (`R ≥ -C` would be a Mertens-type lower bound for primes in progressions, which the tree does
not contain). The logarithm is bounded dyadically: `ℓ ≤ L F` when `a ≤ 2^L b`.

Proved here, as object derivations for free terms:

* `radius_cap`: `|X/Y| ≤ A/B` from `X B ≤ A Y`;
* `bounded_rescale`: `|q| ≤ A/B` and `A/B ≤ A'/B'` give `|q| ≤ A'/B'`;
* `harmonic_dyadic_upper`: `S(2^k A, F) ≤ S(A, F) + k F` for `A ≥ 1` (each doubling of the
  harmonic sum adds at most `F`, by `harmonic_suffix_bound`), by quantifier-free induction on `k`;
* `fractional_log_cap`: `ℓ = S(a m, F) - S(b m, F) ≤ L F` when `a ≤ 2^L b`, `b, m ≥ 1`;
* `density_cap`: under `sourceReady` and `a ≤ 2^L b`, `|ρ_i| ≤ a (2 + L + c₊)/b`.

The near row of the node is NOT used: the upper bound holds at every node.

Not proved here: nothing is assumed beyond the displayed hypotheses. The constant `2 + L + c₊`
grows like `log₂ y`, not uniformly: a cap independent of the node would need the lower bound
`P/Q ≥ N/Q - C` of the smoothed prime sum, which is not available and is not needed downstream
(`DensityUpperJoin` absorbs `L` into the normalisation).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DensityUpperCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open CenteredGeometricPrimeModelGuard (totient_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_represents radius_numerator_norm)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded bounded_of_cleared bounded_to_cleared)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen density sourceReady)
open PrimeRemainderPositiveLaplaceBarrier (barrier barrier_bounds)
open PrimeRemainderDyadicCutoffBound (rightCutoff meshFactor dyadic_mesh_factor)
open PrimeRemainderFractionalCenteredBound (fractionalPos fractionalNeg fractionalDen)
open PrimeRemainderFractionalHarmonicLog (fractionalLog harmonic_suffix_bound)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### Magnitude bounds -/

/-- **The rational point `X/Y` is at most `A/B`** when `X B ≤ A Y`. -/
theorem radius_cap (X Y A B : PTm n) (hY : Γ ⊢[PRAAx] le one Y) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] le (X*B) (A*Y)) : Γ ⊢[PRAAx] bounded (radiusPoint X Y) A B :=
  bounded_of_cleared _ _ Y A B hY hB (radius_represents X Y hY)
    (le_congr ((congrMul (.eqRefl _) (radius_numerator_norm X)).eqTrans (by ipra_ring)).eqSymm
      (by ipra_ring) (Common.mul_le_mul h h))

/-- **Weakening a magnitude bound**: `|q| ≤ A/B` and `A B' ≤ A' B` give `|q| ≤ A'/B'`. -/
theorem bounded_rescale (q A B A' B' : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hB' : Γ ⊢[PRAAx] le one B')
    (h : Γ ⊢[PRAAx] bounded q A B) (hAB : Γ ⊢[PRAAx] le (A*B') (A'*B)) : Γ ⊢[PRAAx] bounded q A' B' := by
  have hE : Γ ⊢[PRAAx] le one (rawDen q) := raw_den_positive q
  have c : Γ ⊢[PRAAx] le ((B*B)*ComplexLogarithmRemainder.normSq (rawGaussian q))
      ((A*A)*(rawDen q*rawDen q)) := bounded_to_cleared q _ (rawDen q) A B hE hB (raw_represents q) h
  exact bounded_of_cleared q _ (rawDen q) A' B' hE hB' (raw_represents q)
    (Common.mul_cancel_le (Common.one_le_mul _ _ hB hB)
      (by ipra_le sl (Common.mul_le_mul hAB hAB)*(𝔞 (rawDen q)*𝔞 (rawDen q))+𝔞 B'*𝔞 B'*sl c))

/-! ### The harmonic logarithm, dyadically -/

/-- The induction formula of `harmonic_dyadic_upper`. -/
def dyadicLaw (A F k : PTm n) : Fm PTm n := le (S (pw two k*A) F) (S A F+k*F)
ipra_subst dyadicLaw [S]

/-- **Each doubling adds at most `F`**: `S(2^k A, F) ≤ S(A, F) + k F` for `A ≥ 1`. -/
theorem harmonic_dyadic_upper (A F k : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] le (S (pw two k*A) F) (S A F+k*F) := by
  ipra_induct k (by simp [le_QF]) using [S]
  · exact le_congr (congrAp2 (sumF hB) ((congrMul (pw_zero two) (.eqRefl A)).eqTrans (one_mul A)) (.eqRefl F)).eqSymm
      ((add_zero _).eqSymm.eqTrans (congrAdd (.eqRefl _) (zero_mul F).eqSymm)) (le_refl _)
  · ipra_step [ih] with [hA]
    let B := pw two (var 0)*Syn.shift A
    have inc := Common.mul_cancel_le (Common.one_le_mul _ _ (pw_one_le Common.one_le_two (var 0)) hA)
      (harmonic_suffix_bound B (Syn.shift F) B)
    refine le_congr (congrAp2 (sumF hB) ?_ (.eqRefl _)).eqSymm (by dsimp only [Syn.shift]; ipra_ring)
      (le_trans (le_trans (Common.le_add_monus _ _) (add_le_add_left _ inc)) (add_le_add_right _ ih))
    exact (congrMul (pw_succ two (var 0)) (.eqRefl _)).eqTrans (by dsimp only [B, Syn.shift]; ipra_ring)

/-- **The harmonic logarithm of `a/b` is at most `L`** (times `F`) when `a ≤ 2^L b`. -/
theorem fractional_log_cap (a b m F L : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one m)
    (hL : Γ ⊢[PRAAx] le a (pw two L*b)) : Γ ⊢[PRAAx] le (fractionalLog a b m F) (L*F) :=
  Order.monus_le_of_le_add (le_trans (S_mono F (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right m hL)))
    (harmonic_dyadic_upper (b*m) F L (Common.one_le_mul _ _ hb hm)))

/-! ### The density -/

/-- **The density cap** `|ρ_i| ≤ a (2 + L + c₊)/b` at a node with `a ≤ 2^L b`. -/
theorem density_cap (g : Grid) (i y L : PTm n) (hs : Γ ⊢[PRAAx] sourceReady g y)
    (hL : Γ ⊢[PRAAx] le (nodeNum g i y) (pw two L*nodeDen g y)) :
    Γ ⊢[PRAAx] bounded (density g i y) (nodeNum g i y*(two+L+scalarAt g.centerPos y)) (nodeDen g y) := by
  let data := g.source
  let a := nodeNum g i y
  let v := scalarAt g.gridClock y
  let b := nodeDen g y
  let j := scalarAt g.nearOrder y
  let Db := unit (scalarAt g.barrierClock y)
  let cpos := scalarAt g.centerPos y
  let m := meshFactor (scalarAt g.logClock y) v
  let N := fractionalNeg data a b m y cpos
  let Q := fractionalDen data a y
  let G := monus (Q*barrier a b j (succ (j+succ j)) Db+Db*N)
    (Db*fractionalPos data a b (rightCutoff a b) y (scalarAt g.centerNeg y))
  let h := phi (scalarAt data.modulus y)
  let F := fact (scalarAt data.horizon y)
  let C := two+L+cpos
  have ha : Γ ⊢[PRAAx] le b a := le_add_right _ _
  have hb : Γ ⊢[PRAAx] le one b := unit_positive v
  have hh : Γ ⊢[PRAAx] le one h := totient_positive _ hs.andE₂.andE₁
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive _
  have hQ : Γ ⊢[PRAAx] le one Q :=
    positive_product _ _ (positive_product _ _
      (positive_product _ _ hh (le_trans hb ha)) (GammaEulerMesh.factorial_positive _)) hF
  -- `ℓ + φ c₊ ≤ φ F (L + c₊)`
  have inner : Γ ⊢[PRAAx] le (fractionalLog a b m F+h*cpos) (h*F*(L+cpos)) := by
    ipra_le sl (fractional_log_cap a b m F L hb (dyadic_mesh_factor _ v hs.andE₁).andE₁ hL)+
      𝔞 L*𝔞 F*sl hh+𝔞 h*𝔞 cpos*sl hF
  -- `N ≤ Q (L + c₊)`
  have hN : Γ ⊢[PRAAx] le N (Q*(L+cpos)) :=
    le_congr (.eqRefl _) (by dsimp only [Q]; unfold fractionalDen; dsimp only [h, F]; ipra_ring)
      (mul_le_mul_left (a*fact (scalarAt data.cutoff y)) inner)
  -- `G ≤ D Q (2 + L + c₊)`
  have hG : Γ ⊢[PRAAx] le G (Db*Q*C) :=
    le_trans (Common.monus_le_self _ _)
      (le_congr (.eqRefl _) (by dsimp only [C]; ipra_ring)
        (add_le_add₂ (mul_le_mul_left Q (barrier_bounds a b j _ Db ha).andE₁) (mul_le_mul_left Db hN)))
  exact radius_cap (a*G) (b*Db*Q) (a*C) b
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ hb (unit_positive _)) hQ) hb (by ipra_le 𝔞 a*𝔞 b*sl hG)

#print axioms radius_cap
#print axioms bounded_rescale
#print axioms harmonic_dyadic_upper
#print axioms fractional_log_cap
#print axioms density_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DensityUpperCap
