import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeSourceDensity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DensityUpperCap

/-!
# The density cap for the node-source density

`DensityUpperCap.density_cap` bounds the density of a grid at one node, `|ρ_i| ≤ a_i (2 + L + c₊)/b`
when `a_i ≤ 2^L b`, under `sourceReady`. Its proof reads `sourceReady` only through two facts at
that node: `1 ≤ q` (so `φ(q) ≥ 1`) and `v ≤ p` (so the mesh factor `m = 4 · 2^(p∸v)` is at least
`1`); it does not read the near row, and it reads no other node. The same proof therefore applies to
the node-source density of `NodeSourceDensity`, with the per-node readiness `nodeReady` in place of
`sourceReady`:

* `node_density_cap`: `|ρ_i| ≤ a_i (2 + L + c₊(k_i, x))/b` for the node-source density at a node
  with `a_i ≤ 2^L b`, from the first two conjuncts of `nodeReady`.

The constant reads the positive centre of the source configured for the node, `c₊(k_i, x)`
(`movingPos` at `(k_i, x)`), instead of one centre of a grid. A uniform constant on a window needs a
uniform bound of the moving centre over the nodes of the window; this is not proved here (see the
report of `NodeSourceWindow`): the centre is a numerator over the factorial horizon of the
configuration of `k_i`, and that horizon grows with the scale of `k_i`.

Not proved here: nothing beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeSourceCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeModelGuard (totient_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen integerCutoff)
open PrimeRemainderPositiveLaplaceBarrier (barrier barrier_bounds)
open PrimeRemainderDyadicCutoffBound (rightCutoff meshFactor dyadic_mesh_factor)
open PrimeRemainderFractionalCenteredBound (fractionalPos fractionalNeg fractionalDen)
open PrimeRemainderFractionalHarmonicLog (fractionalLog)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open NearRowsCofinal (movingSource movingNeg movingPos)
open DensityUpperCap (radius_cap fractional_log_cap)
open NodeSourceDensity (nodeDensity nodeInput nodeLog nodeReady)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- **The density cap at one node of the node-source density** `|ρ_i| ≤ a (2 + L + c₊(k_i, x))/b`
at a node with `a ≤ 2^L b`. -/
theorem node_density_cap (g : Grid) (S : Inputs) (t : PTm 1) (i x L : PTm n)
    (ready : Γ ⊢[PRAAx] nodeReady g S t i x)
    (hL : Γ ⊢[PRAAx] le (nodeNum g i x) (pw two L*nodeDen g x)) :
    Γ ⊢[PRAAx] bounded (nodeDensity g S t i x)
      (nodeNum g i x*(two+L+scalarAt (movingPos S t) (nodeInput g i x))) (nodeDen g x) := by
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
  let C := two+L+cpos
  have ha : Γ ⊢[PRAAx] le b a := le_add_right _ _
  have hb : Γ ⊢[PRAAx] le one b := unit_positive v
  have hh : Γ ⊢[PRAAx] le one h := totient_positive _ ready.andE₂.andE₁
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive _
  have hQ : Γ ⊢[PRAAx] le one Q :=
    positive_product _ _ (positive_product _ _
      (positive_product _ _ hh (le_trans hb ha)) (GammaEulerMesh.factorial_positive _)) hF
  -- `ℓ + φ c₊ ≤ φ F (L + c₊)`
  have inner : Γ ⊢[PRAAx] le (fractionalLog a b m F+h*cpos) (h*F*(L+cpos)) := by
    ipra_le sl (fractional_log_cap a b m F L hb (dyadic_mesh_factor _ v ready.andE₁).andE₁ hL)+
      𝔞 L*𝔞 F*sl hh+𝔞 h*𝔞 cpos*sl hF
  -- `N ≤ Q (L + c₊)`
  have hN : Γ ⊢[PRAAx] le N (Q*(L+cpos)) :=
    le_congr (.eqRefl _) (by dsimp only [Q]; unfold fractionalDen; dsimp only [h, F]; ipra_ring)
      (mul_le_mul_left (a*fact (scalarAt data.cutoff X)) inner)
  -- `G ≤ D Q (2 + L + c₊)`
  have hG : Γ ⊢[PRAAx] le G (Db*Q*C) :=
    le_trans (Common.monus_le_self _ _)
      (le_congr (.eqRefl _) (by dsimp only [C]; ipra_ring)
        (add_le_add₂ (mul_le_mul_left Q (barrier_bounds a b j _ Db ha).andE₁) (mul_le_mul_left Db hN)))
  exact radius_cap (a*G) (b*Db*Q) (a*C) b
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ hb (unit_positive _)) hQ) hb (by ipra_le 𝔞 a*𝔞 b*sl hG)

#print axioms node_density_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeSourceCap
