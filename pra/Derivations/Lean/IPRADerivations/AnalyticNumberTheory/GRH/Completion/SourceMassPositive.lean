import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceMassGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideRightConcrete
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.TotientCorollaries
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.EulerProduct

/-!
# The concrete twisted sources have positive mass

`DecayGridMass.mass_positive_example` showed `mass ≥ 1` for the concrete source of `DecayGridConcrete` at one
explicit point. This module shows it at every point `(q, d, a, b, j, H)` with `q ≥ 1`, `d` a prime prime to
`q`, `b ≥ 1`, for every precision `m` with `d·q ≤ 2^{m+3}`, both for `decayGrid` (`DecayGridConcrete`) and for
`wideGrid` (`WideRightConcrete`).

The row used is `r = d^{φ(q)}` (`SourceMassRow`): `r ≡ 1 (q)` by Euler, `gcd(r, d) = d ≠ 1`, so its twisted
weight is `1` and its row weight is `w(d) ≥ 1`; no primes in progressions are used. Both grids have the
source cutoff `N = E^b`, `E = decayCutoff q b b m = 2^{2K}`, `K = C₀ + t ≥ C₀ ≥ 2^{m+3}`, so

  `d^{φ(q)} ≤ d^q ≤ (2^d)^q = 2^{dq} ≤ 2^{2K·b} = N`   once `d·q ≤ 2^{m+3}`.

* `phi_le_self`: `φ(q) ≤ q` for `q ≥ 1`.
* `cutoff_covers`: `d^{φ(q)} ≤ gridCutoff q b m` for `q, d, b ≥ 1` and `d·q ≤ 2^{m+3}`.
* `precision_covers`: `d·q ≤ m` implies `d·q ≤ 2^{m+3}`.
* `mass_positive`: `1 ≤ mass (decayGrid q d a b j H m) x` at `x = var 0`.
* `mass_positive_wide`: `1 ≤ mass (wideGrid S q d a b j H m) x` at `x = var 0`.

Not proved here (explicit hypotheses of `mass_positive` and `mass_positive_wide`): `1 ≤ q`, `d` prime,
`gcd(q, d) = 1`, `1 ≤ b`, and the precision bound `hdq : d·q ≤ 2^{m+3}`. Some bound of `d` against the
cutoff is necessary, because the cutoff `N = E^b` of the schedule does not depend on `d`: if `d > N` and
every prime `p ≤ N` is a square modulo `d` (such primes `d` exist for every `N`, by quadratic reciprocity
and Dirichlet's theorem), then every prime power `r ≤ N` is a unit square modulo `d` and every row weight
below the cutoff is `0`, so `mass = 0`. Without the bound one would need, for the given `d`, a prime power
`p^k ≤ N`, `p^k ≡ 1 (q)`, that is a non-residue modulo `d` (a prime in a progression modulo `q` with a
prescribed Legendre symbol modulo `d`), which is not available; the existing unconditional supply
`PrimeWindowTowerFinalSupply.tower_supply` gives primes `≡ 1 (mod M^e)` (`4 | M`, `e ≥ 2`) with no
control of the Legendre symbol.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceMassPositive

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody)
open GaussianCoefficientNameBounds (unit unit_positive)
open GeneratedExponentTables (count)
open DecayGridConcrete (decayGrid decayMesh decayPoint gridCutoff scalarAt_var)
open DecayScheduleFeasible (decayCutoff decayConst decayExponent le_unit_self cutoff_power)
open PrimeRemainderMellinPrimePrimitive (mass)
open SignedGammaWindowSelection.Grid (scalarAt)
open SourceMassGrid (mass_positive_grid)
open SourceMassRow (two_le_prime)
open WideRightConcrete (wideGrid wideMesh widePoint)

section General

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `φ(q) ≤ q` for `q ≥ 1`. -/
theorem phi_le_self {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) : Γ ⊢[PRAAx] le (phi q) q := by
  refine .orE (lt_or_le one q) (le_of_lt (TotientCorollaries.phi_lt Prf.hyp0)) ?_
  have e : (le q one :: Γ) ⊢[PRAAx] q ≐ one := le_antisymm Prf.hyp0 hq.wk
  exact le_congr ((congrAp2 (sumF totBody) e e).eqTrans EulerProduct.phi_one).eqSymm (.eqRefl _) hq.wk

/-- `d·q ≤ m` implies `d·q ≤ 2^{m+3}`. -/
theorem precision_covers {d q m : PTm n} (h : Γ ⊢[PRAAx] le (d*q) m) :
    Γ ⊢[PRAAx] le (d*q) (unit (succ m+two)) :=
  le_trans (by ipra_le! with [h] : Γ ⊢[PRAAx] le (d*q) (succ m+two)) (le_unit_self _)

/-- **The source cutoff of the schedule reaches `d^{φ(q)}`** once `d·q ≤ 2^{m+3}`. -/
theorem cutoff_covers (q d b m : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] le one b) (hdq : Γ ⊢[PRAAx] le (d*q) (unit (succ m+two))) :
    Γ ⊢[PRAAx] le (pw d (phi q)) (gridCutoff q b m) := by
  let K := decayExponent q b b m
  have hK : Γ ⊢[PRAAx] le (unit (succ m+two)) K :=
    le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (succ m+two))
      (Common.one_le_mul _ _ (Common.one_le_succ _) (le_add_left one _))) :
      Γ ⊢[PRAAx] le (unit (succ m+two)) (decayConst q b b m)) (le_add_right _ _)
  exact le_trans (pw_le_pw_exp hd (phi_le_self hq))
    (le_trans (pw_le_pw q (le_unit_self d))
      (le_congr (pw_pow two d q).eqSymm (cutoff_power q b b m).eqSymm
        (pw_le_pw_exp Common.one_le_two
          (by ipra_le! with [hdq, hK, mul_le_mul_left (K+K) hb] : Γ ⊢[PRAAx] le (d*q) ((K+K)*b)))))

end General

variable {Γ : List (Fm PTm 1)}

private theorem mass_positive_of_point (g : PrimeRemainderDyadicLaplaceQuadrature.Grid) (q d b m p : PTm 1)
    (eTwist : scalarAt g.source.twist (var 0) = d) (eModulus : scalarAt g.source.modulus (var 0) = q)
    (eCutoff : scalarAt g.source.cutoff (var 0) = gridCutoff q b m)
    (eMesh : scalarAt g.source.mesh (var 0) = GammaEulerConstantName.mesh p)
    (eHorizon : scalarAt g.source.horizon (var 0) = GammaEulerConstantName.mesh p*pw two (two*(two*gridCutoff q b m)))
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (hdq : Γ ⊢[PRAAx] le (d*q) (unit (succ m+two))) :
    Γ ⊢[PRAAx] le one (mass g (var 0)) := by
  let M := GammaEulerConstantName.mesh p; let N := gridCutoff q b m
  have hM : Γ ⊢[PRAAx] le one M := Common.one_le_mul _ _ (Common.one_le_succ (num 3)) (unit_positive p)
  have hN1 : Γ ⊢[PRAAx] le one N := pw_one_le (unit_positive _) b
  have hP2 : Γ ⊢[PRAAx] le two (pw two (two*(two*N))) := le_base_pw (by ipra_le! with [hN1])
  exact mass_positive_grid g (var 0) q d M (M*pw two (two*(two*N))) eTwist eModulus eMesh eHorizon hq hd hc hM
    (by ipra_le! with [mul_le_mul_left M hP2, hM])
    (by rw [eCutoff]; exact cutoff_covers q d b m hq (le_trans Common.one_le_two (two_le_prime hd)) hb hdq)

/-- **The concrete twisted source has positive mass** at every point with `q ≥ 1`, `d` a prime prime to
`q`, `b ≥ 1`, and every precision `m` with `d·q ≤ 2^{m+3}`. -/
theorem mass_positive (q d a b j H m : PTm 1) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hc : Γ ⊢[PRAAx] gcd q d ≐ one) (hb : Γ ⊢[PRAAx] le one b)
    (hdq : Γ ⊢[PRAAx] le (d*q) (unit (succ m+two))) :
    Γ ⊢[PRAAx] le one (mass (decayGrid q d a b j H m) (var 0)) :=
  mass_positive_of_point (decayGrid q d a b j H m) q d b m (decayPoint q d a b j H m)
    (scalarAt_var _) (scalarAt_var _) (scalarAt_var _) (scalarAt_var _) (scalarAt_var _) hq hd hc hb hdq

/-- **The twisted source on the wide strip has positive mass**, under the same conditions. -/
theorem mass_positive_wide (S q d a b j H m : PTm 1) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hc : Γ ⊢[PRAAx] gcd q d ≐ one) (hb : Γ ⊢[PRAAx] le one b)
    (hdq : Γ ⊢[PRAAx] le (d*q) (unit (succ m+two))) :
    Γ ⊢[PRAAx] le one (mass (wideGrid S q d a b j H m) (var 0)) :=
  mass_positive_of_point (wideGrid S q d a b j H m) q d b m (widePoint S q d a b j H m)
    (scalarAt_var _) (scalarAt_var _) (scalarAt_var _) (scalarAt_var _) (scalarAt_var _) hq hd hc hb hdq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceMassPositive
