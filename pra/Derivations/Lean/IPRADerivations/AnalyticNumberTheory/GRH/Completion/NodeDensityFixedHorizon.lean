import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeCentresDensity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BlockGridRoom
import IPRADerivations.Combinatorics.FactorialGrowth
import IPRADerivations.Foundations.PowerTactics

/-!
# The horizon factorial pays the node mesh times a free power, and the prime error is small

Notation of `NodeCoefficientsNode` and `NodeCentresDensity`: at node `i` of a grid `g` at the datum
`x` (node `a_i`, `b = 2^v`, cutoff `k_i`, packed input `X_i = (k_i, x)`), the node source
`σ_i = nodeSource g s₀` has mesh `M_i = 4·2^{p_i}` (`p_i` the log clock of the moving configuration
at `X_i`) and horizon factorial `F_i = H_i!`; a fixed source `τ` read at `Y` has mesh `M'`, horizon
factorial `F'` and cutoff `N`. The prime error of `node_prime_part_close` is `W_i/B_i` with

    W_i = 2·N!·E_i·hingeMass(a_i, b, k_i, k_i!),   B_i = M_i M' k_i! F_i N! F' a_i b,
    E_i = meshError M_i M' F_i F' k_i.

## What bounds the node horizon from below

For any configuration `c` and input `z`, the harmonic horizon is `H = 2·commonHorizon`, and the
arithmetic horizon of the left source is the later harmonic horizon
`mesh(p)·(S + 1) + (… + (D + harmonicMin))`, so it is at least `mesh(p)` and at least the free field
`harmonicMin(c)(z)`. Hence `H ≥ mesh(p) + harmonicMin(z)`, and factorial growth
(`FactorialGrowth.mul_pow_le_fact`: `m·2^K ≤ (m + K)!`) gives

    mesh(p)·2^{harmonicMin(z)} ≤ H!                                  (`config_horizon_floor`).

For the moving configuration read at `X_i`, `harmonicMin` is that of `s₀` at the datum `x`
(`node_horizon_pays`): `M_i·2^{harmonicMin(s₀)(x)} ≤ F_i` at every node. The free field
`harmonicMin(s₀)` therefore raises `F_i/M_i` uniformly in the window.

## Results (arbitrary terms, arbitrary context)

* `quo_le_dividend`: `⌊F/j⌋ ≤ F` for every `j` (also `j = 0`);
* `hinge_mass_le`: `hingeMass(a, b, k, F) ≤ (k + 1)·F·a`;
* `config_log_floor`, `config_horizon_floor`: the log floor and the horizon floor of any configuration;
* `node_horizon_pays`: `M_i·2^{harmonicMin(s₀)(x)} ≤ F_i`;
* `prime_small_core`: the algebra: with `T = 8·(k + 1)·2^ρ`, if `T ≤ M`, `T ≤ M'`, `M·(k + 1)·T ≤ F`,
  `M'·(k + 1)·T ≤ F'`, `hm ≤ (k + 1)·K·a` and `1 ≤ b`, then `2N·E·hm·2^ρ ≤ M M' K F N F' a b`;
* `node_prime_small`: **`primeSmall` of `NodeCentresDensity.node_density_small` discharged**:
  `W_i·2^ρ ≤ B_i` as soon as

      T ≤ mesh(logMin(s₀)(x)),   (k_i + 1)·T ≤ 2^{harmonicMin(s₀)(x)},
      T ≤ M',                     M'·(k_i + 1)·T ≤ F'                (T = 8·(k_i + 1)·2^ρ).

  The first two are lower bounds on the free fields `logMin(s₀)`, `harmonicMin(s₀)` at the datum;
  the last two are the same conditions on the fixed source (for the fixed source of
  `NodeDensityFixedSource` they are again lower bounds on `logMin`, `harmonicMin` of its
  configuration).

Not proved here: nothing beyond the displayed hypotheses. The bound uses `h(y_i) ≤ k_i + 1` for the
hinge mass and drops the factor `1/b`; it is crude in `k_i`, and the free fields have to absorb a
factor `(k_i + 1)²` (they are programs of the datum, so a window needs them at its last node).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeDensityFixedHorizon

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit unit_positive)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen integerCutoff)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderPairedSourceConfiguration (Inputs commonGrid harmonicHorizon sourceStages
  doubled_harmonic_horizons_paid)
open PrimeRemainderSharedEulerClocks (harmonic_horizon_payments laterHarmonicHorizon later_harmonic_at)
open PrimeRemainderRationalCutoffMonotonicity (body parameters body_at subst_parameters)
open PrimeRemainderWindowFloorReadiness (floorLogStage)
open PrimeRemainderWindowIntegerSmoothing (at_cutoff_field)
open SignedGammaWindowSelection.Grid (scalarAt)
open NearRowsCofinal (movingConfig)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open NodeSourceDensity (nodeInput node_mesh later_log_floor)
open NodeCoefficientsMesh (meshError)
open NodeCoefficientsPrefix (hingeMass hingeWeight hinge_weight_at)
open NodeCoefficientsNode (nodeSource node_mesh_floor)
open NodeCentresDensity (primeError primeDen)
open BlockGridRoom (source_horizon_floor)
open LeanProofs.IPRA.Combinatorics.FactorialGrowth (mul_pow_le_fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The hinge mass -/

/-- Variables `0 = z`, `1 = K`. -/
private abbrev quoLeF : Fm PTm 2 := le (quo (var 0) (var 1)) (var 0)

private theorem quo_le₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] quoLeF := by
  ipra_ind (le_QF _ _) [quoLeF, subst_le, subst_ap2]
  · exact le_congr (quo_zero _).eqSymm (.eqRefl _) (le_refl _)
  · exact le_congr (quo_succ _ _).eqSymm ((add_succ _ _).eqTrans (congrSucc (add_zero _)))
      (add_le_add₂ Prf.hyp0 (Common.eqb_le_one _ _))

/-- **`⌊F/j⌋ ≤ F`** for every `j`. -/
theorem quo_le_dividend (F j : PTm n) : Γ ⊢[PRAAx] le (quo F j) F := by
  simpa [quoLeF] using inst (Γ := Γ) quo_le₀ (![F, j] : Fin 2 → PTm n)

/-- One row of the hinge mass is at most `F·a`. -/
theorem hinge_row (j a b F : PTm n) :
    Γ ⊢[PRAAx] le (inst2 (body hingeWeight) j (parameters one a b F)) (F*a) := by
  have e := body_at (Γ := Γ) hingeWeight j one a b F; rw [hinge_weight_at] at e
  exact le_congr e.eqSymm (.eqRefl _) (le_congr (one_mul _).eqSymm (.eqRefl _)
    (Common.mul_le_mul (quo_le_dividend F j) (Common.monus_le_self a (b*j))))

/-- **The hinge mass is at most `(k + 1)·F·a`.** -/
theorem hinge_mass_le (a b k F : PTm n) :
    Γ ⊢[PRAAx] le (hingeMass a b k F) (succ k*(F*a)) := by
  unfold hingeMass PrimeRemainderRationalCutoffMonotonicity.numerator
  apply sum_le_uniform_bound
  ipra_enter [i] using [subst_parameters, Syn.shift, one, PTm.subst_zero, PTm.subst_succ, PTm.subst_mul]
  exact hinge_row _ _ _ _

/-! ### The floors of a configuration -/

/-- The log clock of a configuration is at least its free log floor. -/
theorem config_log_floor (s : Inputs) (y : PTm n) :
    Γ ⊢[PRAAx] le (scalarAt s.logMin y) (scalarAt (sourceStages s s.leftModulus).log y) :=
  le_trans
    (by show Γ ⊢[PRAAx] le _ (scalarAt (s.logMin+floorLogStage (commonGrid s) (var 0) s.exponent) y)
        simp only [scalarAt, PTm.subst_add]; exact le_add_right _ _)
    (later_log_floor _ _ _ _ _ _ _ _ y)

/-- **The horizon factorial of a configuration pays its mesh times `2^{harmonicMin}`.** -/
theorem config_horizon_floor (c : Inputs) (z : PTm n) :
    Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh (scalarAt (sourceStages c c.leftModulus).log z)*
        unit (scalarAt c.harmonicMin z))
      (fact (scalarAt (harmonicHorizon c) z)) := by
  have hA2 : Γ ⊢[PRAAx] le (scalarAt c.harmonicMin z) (scalarAt (sourceStages c c.leftModulus).arithmeticHorizon z) := by
    show Γ ⊢[PRAAx] le _ (scalarAt (laterHarmonicHorizon (sourceStages c c.leftModulus).log (commonGrid c).denominator _ _ c.harmonicMin) z)
    rw [later_harmonic_at]; exact (harmonic_horizon_payments _ _ _ _ _).andE₁
  refine mul_pow_le_fact (GammaEulerConstantName.mesh_positive _) ?_
  ipra_le! with [source_horizon_floor (Γ := Γ) c c.leftModulus z, hA2,
    (doubled_harmonic_horizons_paid (Γ := Γ) c z).andE₁]

/-- **At every node the horizon factorial pays the node mesh times `2^{harmonicMin(s₀)(x)}`.** -/
theorem node_horizon_pays (g : Grid) (s₀ : Inputs) (i x : PTm n) :
    Γ ⊢[PRAAx] le (scalarAt (nodeSource g s₀).mesh (nodeInput g i x)*unit (scalarAt s₀.harmonicMin x))
      (fact (scalarAt (nodeSource g s₀).horizon (nodeInput g i x))) :=
  let S := liftInputs s₀; let t := lift (blockOrder g); let k := integerCutoff g i x
  le_congr (congrMul (node_mesh S t (pairT k x)).eqSymm
    (congrAp2 powF (at_cutoff_field s₀.harmonicMin k x) (.eqRefl two))) (.eqRefl _)
    (config_horizon_floor (movingConfig S t) (pairT k x))

/-! ### The prime error is small -/

/-- **The algebra of the small prime error**, with `T = 8·(k + 1)·V`. -/
theorem prime_small_core (M M' F F' K N a b k V hm : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (hM : Γ ⊢[PRAAx] le (num 8*(succ k*V)) M) (hM' : Γ ⊢[PRAAx] le (num 8*(succ k*V)) M')
    (hF : Γ ⊢[PRAAx] le (M*(succ k*(num 8*(succ k*V)))) F)
    (hF' : Γ ⊢[PRAAx] le (M'*(succ k*(num 8*(succ k*V)))) F')
    (hhm : Γ ⊢[PRAAx] le hm (succ k*(K*a))) :
    Γ ⊢[PRAAx] le (two*N*meshError M M' F F' k*hm*V) (M*M'*K*F*N*F'*a*b) := by
  have ET : Γ ⊢[PRAAx] le (meshError M M' F F' k*(num 8*(succ k*V))) (num 4*(M*M'*F*F')) := by
    ipra_le! with [hF', hF, hM', hM] using [meshError]
  ipra_le! with [hhm, mul_le_mul_left (N*K*a) ET, hb]

/-- **The prime error at a node is at most `2^{-ρ}`** (`primeSmall` of
`NodeCentresDensity.node_density_small`), from lower bounds on the free fields `logMin(s₀)` and
`harmonicMin(s₀)` at the datum and the same conditions on the fixed source. -/
theorem node_prime_small (g : Grid) (s₀ : Inputs) (τ : SmoothingData) (i x Y ρ : PTm n)
    (hT : Γ ⊢[PRAAx] le (num 8*(succ (integerCutoff g i x)*unit ρ))
      (GammaEulerConstantName.mesh (scalarAt s₀.logMin x)))
    (hH : Γ ⊢[PRAAx] le (succ (integerCutoff g i x)*(num 8*(succ (integerCutoff g i x)*unit ρ)))
      (unit (scalarAt s₀.harmonicMin x)))
    (hT' : Γ ⊢[PRAAx] le (num 8*(succ (integerCutoff g i x)*unit ρ)) (scalarAt τ.mesh Y))
    (hF' : Γ ⊢[PRAAx] le (scalarAt τ.mesh Y*(succ (integerCutoff g i x)*(num 8*(succ (integerCutoff g i x)*unit ρ))))
      (fact (scalarAt τ.horizon Y))) :
    Γ ⊢[PRAAx] le (primeError g s₀ τ i x Y*unit ρ) (primeDen g s₀ τ i x Y) :=
  let k := integerCutoff g i x; let M := scalarAt (nodeSource g s₀).mesh (nodeInput g i x)
  prime_small_core _ _ _ _ _ _ _ _ k (unit ρ) _ (unit_positive (scalarAt g.gridClock x))
    (le_trans hT (node_mesh_floor g s₀ i x)) hT'
    (le_trans (mul_le_mul_left M hH) (node_horizon_pays g s₀ i x)) hF'
    (hinge_mass_le (nodeNum g i x) (nodeDen g x) k (fact k))

#print axioms quo_le_dividend
#print axioms hinge_mass_le
#print axioms config_log_floor
#print axioms config_horizon_floor
#print axioms node_horizon_pays
#print axioms prime_small_core
#print axioms node_prime_small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeDensityFixedHorizon
