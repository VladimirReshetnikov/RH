import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinPrimeTranspose
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinWeightedFold

/-! The actual finite Mellin prime subtotal is close to the explicit
sum of its clipped endpoint primitives with its original mass budget. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinPrimePrimitive

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianEulerExponentCompactBounds (subst_source)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianNamedDifferenceQuotient (separated subst_separated)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (column columnSumBody column_sum_at)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderMellinActivePrimitive (primitive primitiveCost active_primitive_against_fold)
open PrimeRemainderMellinPrimeRows (primeRow sourceMass source_mass_positive)
open PrimeRemainderMellinPrimeTranspose (column_readback covers matrix nodeBody prime_quadrature_transposed)
open PrimeRemainderMellinWeightedFold (weightedTerms weighted_sum_distance)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (p : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt p x) = scalarAt p (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

def ready (g : Grid) (p z B : PTm 1) (R T N x : PTm n) : Fm PTm n :=
  let Z := scalarAt z x
  let D := scalarAt B x
  let Y := shifted Z D
  let v := scalarAt g.gridClock x
  let b := nodeDen g x
  separated Z D ⋏ separated Y D ⋏
  GaussianEulerExponentCompactBounds.source Y R D one ⋏
  GaussianEulerExponentCompactBounds.source (shifted Y D) R D one ⋏
  le (nodeNum g zero x+N) (T*b) ⋏ le (R+one) b ⋏ le (v+v) (scalarAt p x)

ipra_subst ready [subst_scalarAt,subst_separated,subst_source,subst_shifted,
  nodeNum,nodeDen,GaussianCoefficientNameBounds.subst_unit]

def massBody (g : Grid) : PTm 2 := succ (var 0)*inst2 (arithmeticCoefficient g.source) (succ (var 0)) (var 1)
def mass (g : Grid) (x : PTm n) : PTm n := ap2 (sumF (massBody g)) (scalarAt g.source.cutoff x) x

theorem mass_at (g : Grid) (j x : PTm n) :
    inst2 (massBody g) j x = succ j*inst2 (arithmeticCoefficient g.source) (succ j) x := by
  change Syn.subst ![j,x] (massBody g) = _
  simp only [massBody,PTm.subst_mul,PTm.subst_succ,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

def primitiveColumn (g : Grid) (p z B : PTm 1) (N j x : PTm n) : PTm n :=
  qmul (primeRow g.source (succ j) x)
    (primitive (scalarAt p x) (scalarAt z x) (scalarAt B x) (succ j) (nodeNum g zero x) (nodeDen g x) N)

def primitiveBody (g : Grid) (p z B : PTm 1) : PTm 2 :=
  primitiveColumn g p z B (fstT (var 1)) (var 0) (sndT (var 1))

private theorem primitive_column_congr (g : Grid) (p z B : PTm 1) (j : PTm n)
    {N N' x y : PTm n} (hN : Γ ⊢[PRAAx] N ≐ N') (hx : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] primitiveColumn g p z B N j x ≐ primitiveColumn g p z B N' j y := by
  ipra_congr (primitiveColumn g p z B (var 0) (var 1) (var 2) : PTm 3) with
    [hN,.eqRefl j,hx] using [primitiveColumn,primitive,PrimeRemainderMellinActivePrimitive.offset,
      PrimeRemainderMellinHinge.pairedPrimitive,PrimeRemainderMellinHinge.paired,
      PrimeRemainderMellinPowerSum.primitiveDiff,PrimeRemainderMellinPowerSum.boundary,GaussianEulerPowerIncrement.point,
      nodeNum,nodeDen,primeRow,sourceMass,subst_scalarAt]

theorem primitive_body_at (g : Grid) (p z B : PTm 1) (N j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (primitiveBody g p z B) j (pairT N x) ≐ primitiveColumn g p z B N j x := by
  have nested :
      Syn.subst ![j,pairT N x] (Syn.subst ![succ (var 0),sndT (var 1)] (arithmeticCoefficient g.source)) =
        Syn.subst ![succ j,sndT (pairT N x)] (arithmeticCoefficient g.source) := by
    simp only [Syn.subst_subst]
    congr 1
    funext i
    fin_cases i <;> simp
  have e : inst2 (primitiveBody g p z B) j (pairT N x) =
      primitiveColumn g p z B (fstT (pairT N x)) j (sndT (pairT N x)) := by
    simp [inst2,primitiveBody,primitiveColumn,primitive,PrimeRemainderMellinActivePrimitive.offset,
      PrimeRemainderMellinHinge.pairedPrimitive,PrimeRemainderMellinHinge.paired,
      PrimeRemainderMellinPowerSum.primitiveDiff,PrimeRemainderMellinPowerSum.boundary,GaussianEulerPowerIncrement.point,
      nodeNum,nodeDen,primeRow,sourceMass,subst_scalarAt,nested]
  rw [e]
  exact primitive_column_congr g p z B j (fst_pair _ _) (snd_pair _ _)

theorem column_against_primitive (g : Grid) (p z B : PTm 1) (R T N j x : PTm n)
    (h : Γ ⊢[PRAAx] ready g p z B R T N x) :
    Γ ⊢[PRAAx] distanceBounded (primitiveColumn g p z B N j x) (column (matrix g p z B) j N x)
      (inst2 (massBody g) j x*primitiveCost R (scalarAt B x) T) (sourceMass g.source x*nodeDen g x) := by
  let b := nodeDen g x
  let a := nodeNum g zero x
  let Z := scalarAt z x
  let D := scalarAt B x
  let P := scalarAt p x
  let v := scalarAt g.gridClock x
  let m := succ j
  let S := sourceMass g.source x
  let A := m*inst2 (arithmeticCoefficient g.source) m x
  have hb : Γ ⊢[PRAAx] le one b := unit_positive v
  have hs : Γ ⊢[PRAAx] le one S := source_mass_positive g.source x
  have raw := active_primitive_against_fold P Z R D T m a v N (Common.one_le_succ _) h.andE₁ h.andE₂.andE₁
    h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₁ (le_add_right _ _)
    h.andE₂.andE₂.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have together := distance_mul_left hs hb (radius_bounded A S hs) raw
  rw [mass_at]
  exact distance_congr (.eqRefl _) (column_readback g p z B N j x).eqSymm (.eqRefl _) (.eqRefl _) together

def primitiveSum (g : Grid) (p z B : PTm 1) (N x : PTm n) : PTm n :=
  sum (primitiveBody g p z B) (scalarAt g.source.cutoff x) (pairT N x)

/-- The literal finite prime quadrature and its explicit endpoint
sum agree up to the mesh error with the original total prime mass. -/
theorem prime_quadrature_against_primitives (g : Grid) (p z B : PTm 1) (R T N x : PTm n)
    (h : Γ ⊢[PRAAx] ready g p z B R T N x) (cover : Γ ⊢[PRAAx] covers g N x) :
    Γ ⊢[PRAAx] distanceBounded (primitiveSum g p z B N x) (sum (nodeBody g p z B) N x)
      (mass g x*primitiveCost R (scalarAt B x) T) (sourceMass g.source x*nodeDen g x) := by
  let f := primitiveBody g p z B
  let M := matrix g p z B
  let k := scalarAt g.source.cutoff x
  let C := primitiveCost R (scalarAt B x) T
  let D := sourceMass g.source x*nodeDen g x
  have hd : Γ ⊢[PRAAx] le one D := positive_product _ _ (source_mass_positive g.source x) (unit_positive _)
  have rows : Γ ⊢[PRAAx] weightedTerms f (columnSumBody M) (massBody g) k (pairT N x) (pairT N x) x C D := by
    unfold weightedTerms
    ipra_enter [live] with [h] using [subst_ready,subst_scalarAt]
    let j : PTm (n+1) := var 0
    let y := Syn.shift x
    let L := Syn.shift N
    let Δ := lt j (Syn.shift k) :: Γ.map Fm.shift
    have raw := column_against_primitive g p z B (Syn.shift R) (Syn.shift T) L j y h
    have e := distance_congr (primitive_body_at g p z B L j y).eqSymm
      (column_sum_at M j L y).eqSymm (.eqRefl _) (.eqRefl _) raw
    simpa [Δ,f,M,k,C,D,L,y,j,Syn.shift,subst_scalarAt,primitiveCost,PrimeRemainderMellinPowerSum.cost,
      PrimeRemainderMellinPowerCell.clockCost,GaussianEulerPowerIncrement.curvature,GaussianEulerPowerIncrement.productRemainder,
      GaussianEulerCompactPowerMajorant.majorant,GaussianEulerCompactPowerMajorant.exponentRadius,sourceMass,nodeDen] using e
  have estimate := weighted_sum_distance f (columnSumBody M) (massBody g) k (pairT N x) (pairT N x) x C D hd rows
  exact distance_congr (.eqRefl _) (prime_quadrature_transposed g p z B N x cover).eqSymm (.eqRefl _) (.eqRefl _) estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinPrimePrimitive
