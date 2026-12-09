import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeSourceWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeSourceCap
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChosenCenterFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderUniformCenterCap
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChartProgramReadback

/-!
# The uniform density cap of the node source, and the node density as a row program

Notation of `NodeSourceDensity`, `NodeSourceWindow`: a grid `g` (nodes `a_i = b + o + i`,
`b = 2^v`), a configuration `s₀`, the node source `S = liftInputs s₀` at the fixed exponent
`t = lift (j + 1)`, `j` the near order of `g`; at the node `i` the packed input is `X_i = (k_i, x)`.

## The centre of the moving source

`NodeSourceCap.node_density_cap` bounds the node density by `a_i (2 + L + c₊(X_i))/b`, where `c₊` is
the positive centre of the moving source, an integer numerator over the factorial `F_i = H(X_i)!` of
the configuration of `k_i`; `F_i` grows with the scale of `k_i`. The centre is the rounding of a
Gaussian rational `Z_i` (`PrimeRemainderCenterObservation.center`) at the centre stage of the
configuration: `|D a - F re D Z| ≤ D`. By `PrimeRemainderUniformCenterCap.center_column_bound` the two
rounded charges satisfy `c₊ + c₋ ≤ F · cap(q, d, J)` as soon as the centre stage is at least the
fixed floor `centerClock 0 q J`; by `PrimeRemainderChosenCenterFloor.center_floor_le_chosen` the
centre stage of every configuration is at least that floor once its scale `a` and its fine
denominator `Q` are at least `1`, which holds for the moving configuration (`a = 2^(⌊blog k/e⌋)`,
`Q = 2^(…)`). The moduli, the twist and the length of the moving configuration are those of `s₀`,
read at the datum, so the cap is

  `C(x) = cap(q(x), d(x), J(x))`                                 (`centreCap s₀ x`),

independent of the node and of every demand.

## Results (arbitrary terms, arbitrary context)

* `moving_centre_cap`: `c₊(X) ≤ F(X) · cap(q(X), d(X), J(X))` for the moving source at every packed
  input `X` at which `q, d` form a source;
* `node_centre_cap`: `c₊(X_i) ≤ F_i · C(x)` at every node, from `srcF` at `x`;
* `uniform_node_density_cap`: **the uniform density cap** `|ρ_i| ≤ a_i (2 + L + C(x))/b` at every node
  with `a_i ≤ 2^L b`, from `srcF` and the clock floor `v(x) ≤ logMin(s₀)(x)` only;
* `nodeDensityBody`, `node_density_body_at`: the node density as a program of `(i, x)`;
* `node_density_window`: positivity of the node density on every window `N` from the inputs of
  `NodeSourceWindow.node_positive_window` (source guards, anchor floor, clock floor, and at every node
  `1 ≤ M` and the scalar inequality at the fixed order `j + 1`).

Not proved here: nothing beyond the displayed hypotheses. The cap of item 1 is proved outright: no
source fact remains open.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeJoinCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeModelGuard (totient_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianPositiveRealArithmetic (positiveTerms)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen integerCutoff)
open PrimeRemainderPositiveLaplaceBarrier (barrier barrier_bounds)
open PrimeRemainderDyadicCutoffBound (rightCutoff meshFactor dyadic_mesh_factor)
open PrimeRemainderFractionalCenteredBound (fractionalPos fractionalNeg fractionalDen)
open PrimeRemainderFractionalHarmonicLog (fractionalLog)
open PrimeRemainderPairedSourceConfiguration (Inputs configuredSource centerStage fineDenominator orderedGrid)
open PrimeRemainderCenterName (source)
open PrimeRemainderCenterObservation (center)
open PrimeRemainderCenterProgram (original_center_at)
open PrimeRemainderChosenCenterFloor (center_floor_le_chosen)
open PrimeRemainderChartProgramReadback (subst_chosenCenterClock subst_uniformCenterCap)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderUniformCenterCap (cap center_column_bound)
open PrimeRemainderWindowIntegerSmoothing (at_cutoff_field)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open NearRowsCofinal (movingConfig movingSource movingNeg movingPos scalarAtCutoff guardRows)
open NearRowsNodes (subst_integerCutoff)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open BlockNodesLift (source_at_packed subst_source)
open BlockNodesGuard (blockFloor)
open DensityUpperCap (radius_cap fractional_log_cap)
open NodeSourceDensity (nodeDensity nodeInput nodeLog nodeReady node_density_positive)
open NodeSourceWindow (node_ready_at node_power_fixed)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The uniform centre cap -/

/-- **The uniform centre cap** `C(x) = cap(q(x), d(x), J(x))` of the configuration `s₀`. -/
def centreCap (s₀ : Inputs) (x : PTm n) : PTm n :=
  cap (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x) (scalarAt s₀.length x)
ipra_subst centreCap [subst_scalarAt, subst_uniformCenterCap]

/-- **The positive centre of the moving source at a packed input** is at most `F · cap(q, d, J)` read
at that input. -/
theorem moving_centre_cap (S : Inputs) (t : PTm 1) (X : PTm n)
    (hSrc : Γ ⊢[PRAAx] source (scalarAt S.leftModulus X) (scalarAt S.twist X)) :
    Γ ⊢[PRAAx] le (scalarAt (movingPos S t) X)
      (fact (scalarAt (movingSource S t).horizon X)*
        cap (scalarAt S.leftModulus X) (scalarAt S.twist X) (scalarAt S.length X)) := by
  let c := movingConfig S t
  let data := configuredSource c S.leftModulus
  let q := scalarAt S.leftModulus X
  let d := scalarAt S.twist X
  let J := scalarAt S.length X
  let a := scalarAt c.geometry.scale X
  let Q := scalarAt (fineDenominator c) X
  let K := scalarAt (orderedGrid c).order X
  let z := center (centerStage c S.leftModulus) data.arithmetic.modulus data.arithmetic.twist c.length
    (table data.arithmetic.modulus data.arithmetic.twist)
  let s := PrimeRemainderChosenMeshChart.centerClock q J a Q K
  have readS : scalarAt (centerStage c S.leftModulus) X = s := by
    simp only [centerStage, scalarAt, subst_chosenCenterClock]
    rfl
  have read : Γ ⊢[PRAAx] scalarAt z X ≐ center s q d J (table q d) := by
    show Γ ⊢[PRAAx] scalarAt (center (centerStage c S.leftModulus) data.arithmetic.modulus data.arithmetic.twist
      c.length (table data.arithmetic.modulus data.arithmetic.twist)) X ≐ _
    rw [original_center_at, readS]
    exact .eqRefl _
  have ha : Γ ⊢[PRAAx] le one a := by
    show Γ ⊢[PRAAx] le one (scalarAt (PrimeRemainderAdmissibleScale.chosenNearScale NearRowsCofinal.cutoffCoordinate
      (PrimeRemainderCofinalNearScale.nearExponent t)) X)
    simp only [PrimeRemainderAdmissibleScale.chosenNearScale, scalarAt, pw, subst_ap2, two, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact pw_one_le Common.one_le_two _
  have hQ : Γ ⊢[PRAAx] le one Q := by
    show Γ ⊢[PRAAx] le one (scalarAt (PrimeRemainderPairFineClock.pairFineDenominator _ _ _ _ _ _ _ _) X)
    simp only [PrimeRemainderPairFineClock.pairFineDenominator, scalarAt, unit, pw, subst_ap2, two, one, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero]
    exact pw_one_le Common.one_le_two _
  have raw := center_column_bound data z X q d J s hSrc (center_floor_le_chosen q J a Q K ha hQ) read
  exact le_trans (le_add_right _ _) raw

/-- **The positive centre at a node** is at most `F_i · C(x)`. -/
theorem node_centre_cap (g : Grid) (s₀ : Inputs) (i x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x)) :
    Γ ⊢[PRAAx] le (scalarAt (movingPos (liftInputs s₀) (lift (blockOrder g))) (nodeInput g i x))
      (fact (scalarAt (movingSource (liftInputs s₀) (lift (blockOrder g))).horizon (nodeInput g i x))*
        centreCap s₀ x) := by
  let k := integerCutoff g i x
  have src : Γ ⊢[PRAAx] source (scalarAt (lift s₀.leftModulus) (pairT k x)) (scalarAt (lift s₀.twist) (pairT k x)) := by
    simpa only [subst_source, scalarAt] using source_at_packed s₀.leftModulus s₀.twist k x srcF
  have h := moving_centre_cap (liftInputs s₀) (lift (blockOrder g)) (pairT k x) src
  have eC : Γ ⊢[PRAAx] cap (scalarAt (lift s₀.leftModulus) (pairT k x)) (scalarAt (lift s₀.twist) (pairT k x))
      (scalarAt (lift s₀.length) (pairT k x)) ≐ centreCap s₀ x := by
    unfold centreCap
    show Γ ⊢[PRAAx] cap (scalarAt (scalarAt s₀.leftModulus (sndT (var 0))) (pairT k x))
      (scalarAt (scalarAt s₀.twist (sndT (var 0))) (pairT k x))
      (scalarAt (scalarAt s₀.length (sndT (var 0))) (pairT k x)) ≐ _
    ipra_congr (cap (var 0) (var 1) (var 2) : PTm 3)
      with [at_cutoff_field s₀.leftModulus k x, at_cutoff_field s₀.twist k x, at_cutoff_field s₀.length k x]
      using [subst_uniformCenterCap]
  exact le_congr (.eqRefl _) (congrMul (.eqRefl _) eC) h

/-! ### The uniform density cap -/

/-- **The uniform density cap at one node**: `|ρ_i| ≤ a_i (2 + L + C(x))/b` at a node with
`a_i ≤ 2^L b`, from the source guard `srcF` and the clock floor. -/
theorem uniform_node_density_cap (g : Grid) (s₀ : Inputs) (i x L : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hL : Γ ⊢[PRAAx] le (nodeNum g i x) (pw two L*nodeDen g x)) :
    Γ ⊢[PRAAx] bounded (nodeDensity g (liftInputs s₀) (lift (blockOrder g)) i x)
      (nodeNum g i x*(two+L+centreCap s₀ x)) (nodeDen g x) := by
  let S := liftInputs s₀
  let t := lift (blockOrder g)
  have ready := node_ready_at (Γ := Γ) g s₀ i x clock srcF.andE₁
  let data := movingSource S t
  let X := nodeInput g i x
  let a := nodeNum g i x
  let v := scalarAt g.gridClock x
  let b := nodeDen g x
  let j := scalarAt g.nearOrder x
  let Db := unit (scalarAt g.barrierClock x)
  let cpos := scalarAt (movingPos S t) X
  let m := meshFactor (scalarAt (nodeLog S t) X) v
  let N := fractionalNeg data a b m X cpos
  let Q := fractionalDen data a X
  let G := monus (Q*barrier a b j (succ (j+succ j)) Db+Db*N)
    (Db*fractionalPos data a b (rightCutoff a b) X (scalarAt (movingNeg S t) X))
  let h := phi (scalarAt data.modulus X)
  let F := fact (scalarAt data.horizon X)
  let Cx := centreCap s₀ x
  let C := two+L+Cx
  have ha : Γ ⊢[PRAAx] le b a := le_add_right _ _
  have hb : Γ ⊢[PRAAx] le one b := unit_positive v
  have hh : Γ ⊢[PRAAx] le one h := totient_positive _ ready.andE₂.andE₁
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive _
  have hQ : Γ ⊢[PRAAx] le one Q :=
    positive_product _ _ (positive_product _ _
      (positive_product _ _ hh (le_trans hb ha)) (GammaEulerMesh.factorial_positive _)) hF
  have hc : Γ ⊢[PRAAx] le cpos (F*Cx) := node_centre_cap g s₀ i x srcF
  -- `ℓ + φ c₊ ≤ φ F (L + C)`
  have inner : Γ ⊢[PRAAx] le (fractionalLog a b m F+h*cpos) (h*F*(L+Cx)) := by
    ipra_le sl (fractional_log_cap a b m F L hb (dyadic_mesh_factor _ v ready.andE₁).andE₁ hL)+
      𝔞 L*𝔞 F*sl hh+𝔞 h*sl hc
  -- `N ≤ Q (L + C)`
  have hN : Γ ⊢[PRAAx] le N (Q*(L+Cx)) :=
    le_congr (.eqRefl _) (by dsimp only [Q]; unfold fractionalDen; dsimp only [h, F]; ipra_ring)
      (mul_le_mul_left (a*fact (scalarAt data.cutoff X)) inner)
  -- `G ≤ D Q (2 + L + C)`
  have hG : Γ ⊢[PRAAx] le G (Db*Q*C) :=
    le_trans (Common.monus_le_self _ _)
      (le_congr (.eqRefl _) (by dsimp only [C]; ipra_ring)
        (add_le_add₂ (mul_le_mul_left Q (barrier_bounds a b j _ Db ha).andE₁) (mul_le_mul_left Db hN)))
  exact radius_cap (a*G) (b*Db*Q) (a*C) b
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ hb (unit_positive _)) hQ) hb (by ipra_le 𝔞 a*𝔞 b*sl hG)

/-! ### The node density as a row program -/

/-- **The node density** as a program of `(node, datum)`. -/
def nodeDensityBody (g : Grid) (s₀ : Inputs) : PTm 2 :=
  nodeDensity g (liftInputs s₀) (lift (blockOrder g)) (var 0) (var 1)

theorem node_density_body_at (g : Grid) (s₀ : Inputs) (i x : PTm n) :
    inst2 (nodeDensityBody g s₀) i x = nodeDensity g (liftInputs s₀) (lift (blockOrder g)) i x := by
  simp [inst2,nodeDensityBody,nodeDensity,nodeInput,nodeDen,nodeNum,integerCutoff,
    subst_scalarAt,subst_pairT,
    PrimeRemainderPositiveLaplaceDensity.densityPoint,PrimeRemainderPositiveLaplaceDensity.gap,
    PrimeRemainderFractionalCenteredBound.fractionalPos,PrimeRemainderFractionalCenteredBound.fractionalNeg,
    PrimeRemainderFractionalCenteredBound.fractionalDen,
    PrimeRemainderFractionalHarmonicLog.fractionalLog,PrimeRemainderRationalCutoffMonotonicity.numerator,
    PrimeRemainderDyadicCutoffBound.meshFactor,PrimeRemainderDyadicCutoffBound.rightCutoff]

/-- **Positivity of the node density on every window above the fixed floor.** -/
theorem node_density_window (g : Grid) (s₀ : Inputs) (M : PTm 1) (N x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (floor : Γ ⊢[PRAAx] le (scalarAt (blockFloor g s₀) x) (integerCutoff g zero x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows g (le one M) N x)
    (scalar : Γ ⊢[PRAAx] guardRows g (scalarAtCutoff (liftInputs s₀) (lift (blockOrder g)) M) N x) :
    Γ ⊢[PRAAx] positiveTerms (nodeDensityBody g s₀) N x := by
  have hq : Γ ⊢[PRAAx] le one (scalarAt s₀.leftModulus x) := srcF.andE₁
  unfold positiveTerms
  ipra_enter [hi] with [srcF, srcG, floor, clock, hq]
    using [subst_source, subst_scalarAt, subst_integerCutoff, PTm.subst_zero]
  rw [node_density_body_at]
  exact (node_density_positive g _ _ (var 0) _ (node_ready_at g s₀ (var 0) _ clock hq)
    (node_power_fixed g s₀ M (var 0) _ srcF srcG floor (unitAtNodes.allOpen.wk.impE hi)
      (scalar.allOpen.wk.impE hi))).andE₁

#print axioms moving_centre_cap
#print axioms node_centre_cap
#print axioms uniform_node_density_cap
#print axioms node_density_body_at
#print axioms node_density_window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeJoinCap
