import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeMass
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeWindow

/-! The original unsigned centered rows satisfy the signed growth
hypotheses of the actual geometric window at a coarse floor computed
from the two source caps. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeWindowGrowth

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeMass (massCaps source_pair_cap subst_massCaps)
open CenteredGeometricPrimeModel (sourceDenominator)
open CenteredGeometricPrimeModelGuard (common_positive totient_positive)
open CenteredGeometricPrimeMoment (Data common negativeMoment positiveMoment)
open CenteredGeometricPrimeSource (sourceNeg sourcePos)
open CenteredGeometricPrimeWindow (favorable_original_cutoff_scaled matchingParameters originalGrid)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (positive_product)
open PrimeRemainderGeometricHinge (lastCutoff primeHinge)
open SignedGammaGeometricMoments (tailCoefficient)
open SignedGammaGeometricWeights (centralScale)
open SignedGammaMomentBudget (order)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceGrowth (f g : Data) : PTm 1 := sourceDenominator f (var 0)+sourceDenominator g (var 0)

def withSourceGrowth (grid : Grid) (f g : Data) : Grid :=
  { grid with growth := sourceGrowth f g }

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (f : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt f x) = scalarAt f (Syn.subst σ x) := by
  simp only [scalarAt, Syn.subst_subst]

/-- The source clearing can be evaluated as a scalar window parameter. -/
theorem subst_sourceDenominator {m : ℕ} (σ : Fin n → PTm m) (data : Data) (x : PTm n) :
    Syn.subst σ (sourceDenominator data x) = sourceDenominator data (Syn.subst σ x) := by
  let L := lastCutoff data.grid data.horizon
  let A := (primeHinge data.grid data.horizon zero).largeBase
  let D {k : ℕ} (y : PTm k) : PTm k := fact (scalarAt L y)*pw (scalarAt A y) (scalarAt data.horizon y)*
    phi (scalarAt data.arithmetic.modulus y)*fact (scalarAt data.arithmetic.horizon y)
  change Syn.subst σ (D x) = D (Syn.subst σ x)
  simp only [D, PTm.subst_mul, PTm.subst_zero, fact, phi, pw, subst_ap2, subst_scalarAt]

theorem source_growth_at (f g : Data) (x : PTm n) :
    scalarAt (sourceGrowth f g) x = sourceDenominator f x+sourceDenominator g x := by
  simp only [scalarAt, sourceGrowth, PTm.subst_add, subst_sourceDenominator, Syn.subst_var]

/-- A coarse denominator covering the full unsigned source cap bounds
each actual source column by that denominator times its raw clearing. -/
theorem source_rows_below_coarse_floor (data : Data) (i x T P C S : PTm n)
    (hi : Γ ⊢[PRAAx] le i (scalarAt data.horizon x))
    (hN : Γ ⊢[PRAAx] le (scalarAt data.horizon x) (scalarAt data.grid.denominator x*T))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (caps : Γ ⊢[PRAAx] massCaps data x P C)
    (floor : Γ ⊢[PRAAx] le (P+C+pw (scalarAt data.grid.scale x) (num 3)*T) S) :
    let Z := sourceDenominator data x
    Γ ⊢[PRAAx] le (inst2 (sourcePos data) i x) (Z*S) ⋏ le (inst2 (sourceNeg data) i x) (Z*S) := by
  intro Z
  have cap := source_pair_cap data i x T P C hi hN hq caps
  have sum : Γ ⊢[PRAAx] le (inst2 (sourcePos data) i x+inst2 (sourceNeg data) i x) (Z*S) :=
    le_trans (by simpa only [inst2, PTm.subst_add] using cap) (mul_le_mul_left Z floor)
  exact .andI (le_trans (le_add_right _ _) sum) (le_trans (le_add_left _ _) sum)

/-- The constructed actual window has both required signed growth
bounds at every row below its horizon. -/
theorem original_window_growth_of_source_caps (grid : Grid) (horizon : PTm 1) (f g : Data)
    (x T Pf Cf Pg Cg : PTm n)
    (hf : Γ ⊢[PRAAx] matchingParameters grid horizon f x)
    (hg : Γ ⊢[PRAAx] matchingParameters grid horizon g x)
    (hN : Γ ⊢[PRAAx] le (scalarAt horizon x) (scalarAt grid.denominator x*T))
    (hqf : Γ ⊢[PRAAx] le one (scalarAt f.arithmetic.modulus x))
    (hqg : Γ ⊢[PRAAx] le one (scalarAt g.arithmetic.modulus x))
    (capsf : Γ ⊢[PRAAx] massCaps f x Pf Cf) (capsg : Γ ⊢[PRAAx] massCaps g x Pg Cg)
    (floorf : Γ ⊢[PRAAx] le (Pf+Cf+pw (scalarAt grid.scale x) (num 3)*T) (scalarAt grid.denominator x))
    (floorg : Γ ⊢[PRAAx] le (Pg+Cg+pw (scalarAt grid.scale x) (num 3)*T) (scalarAt grid.denominator x)) :
    let geo := originalGrid (withSourceGrowth grid f g) horizon f g
    let N := scalarAt horizon x
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ geo.growthAt (var 0) (Syn.shift x)) := by
  intro geo N
  let S := scalarAt grid.denominator x
  have fN : Γ ⊢[PRAAx] N ≐ scalarAt f.horizon x := hf.andE₂.andE₂.andE₂
  have gN : Γ ⊢[PRAAx] N ≐ scalarAt g.horizon x := hg.andE₂.andE₂.andE₂
  have fCut : Γ ⊢[PRAAx] le (scalarAt f.horizon x) (scalarAt f.grid.denominator x*T) :=
    le_congr fN (congrMul hf.andE₂.andE₁ (.eqRefl T)) hN
  have gCut : Γ ⊢[PRAAx] le (scalarAt g.horizon x) (scalarAt g.grid.denominator x*T) :=
    le_congr gN (congrMul hg.andE₂.andE₁ (.eqRefl T)) hN
  have fFloor : Γ ⊢[PRAAx] le (Pf+Cf+pw (scalarAt f.grid.scale x) (num 3)*T) S :=
    le_congr (congrAdd (.eqRefl _) (congrMul (congrAp2 powF (.eqRefl _) hf.andE₁) (.eqRefl _))) (.eqRefl _) floorf
  have gFloor : Γ ⊢[PRAAx] le (Pg+Cg+pw (scalarAt g.grid.scale x) (num 3)*T) S :=
    le_congr (congrAdd (.eqRefl _) (congrMul (congrAp2 powF (.eqRefl _) hg.andE₁) (.eqRefl _))) (.eqRefl _) floorg
  ipra_enter [hi] with [fN,gN,fCut,gCut,hqf,hqg,capsf,capsg,fFloor,gFloor] using
    [subst_scalarAt, subst_massCaps, N, S]
  let i : PTm (n+1) := var 0
  let y := Syn.shift x
  let s := scalarAt grid.denominator y
  let a := pw (scalarAt grid.scale y) (num 3)
  let Zf := sourceDenominator f y
  let Zg := sourceDenominator g y
  let Δ := lt i (scalarAt horizon y) :: Γ.map Fm.shift
  have hiF : Δ ⊢[PRAAx] le i (scalarAt f.horizon y) := le_congr (.eqRefl _) fN (le_of_lt hi)
  have hiG : Δ ⊢[PRAAx] le i (scalarAt g.horizon y) := le_congr (.eqRefl _) gN (le_of_lt hi)
  have fcap := source_rows_below_coarse_floor f i y (Syn.shift T) (Syn.shift Pf) (Syn.shift Cf)
    s hiF fCut hqf capsf fFloor
  have gcap := source_rows_below_coarse_floor g i y (Syn.shift T) (Syn.shift Pg) (Syn.shift Cg)
    s hiG gCut hqg capsg gFloor
  have fpay : Δ ⊢[PRAAx] le (Zf*s) ((Zf+Zg)*(s+a*i)) :=
    Common.mul_le_mul (le_add_right Zf Zg) (le_add_right _ _)
  have gpay : Δ ⊢[PRAAx] le (Zg*s) ((Zf+Zg)*(s+a*i)) :=
    Common.mul_le_mul (le_add_left Zg Zf) (le_add_right _ _)
  change Δ ⊢[PRAAx] le (inst2 (sourceNeg f) i y)
    (inst2 (sourcePos f) i y+scalarAt (sourceGrowth f g) y*(s+a*i)) ⋏
    le (inst2 (sourcePos g) i y) (inst2 (sourceNeg g) i y+scalarAt (sourceGrowth f g) y*(s+a*i))
  rw [source_growth_at]
  exact .andI (le_trans fcap.andE₂ (le_trans fpay (le_add_left _ _)))
    (le_trans gcap.andE₁ (le_trans gpay (le_add_left _ _)))

/-- Enlarge the two independently paid raw moment allowances to their
shared source scale for the concrete window. -/
theorem combine_source_allowances (S m Zf Zg Bf Bg Gf Gg : PTm n)
    (hf : Γ ⊢[PRAAx] le Bf ((S*m)*(Zf*Gf))) (hg : Γ ⊢[PRAAx] le Bg ((S*m)*(Zg*Gg))) :
    Γ ⊢[PRAAx] le (Bf+Bg) ((S*(Zf+Zg))*m*(Gf+Gg)) := by
  have f := Common.mul_le_mul (Γ := Γ) (le_add_right Zf Zg) (le_refl Gf)
  have g := Common.mul_le_mul (Γ := Γ) (le_add_left Zg Zf) (le_refl Gg)
  have together := add_le_add₂ (le_trans hf (mul_le_mul_left (S*m) f))
    (le_trans hg (mul_le_mul_left (S*m) g))
  exact le_congr (.eqRefl _) (by ipra_ring) together

private theorem source_denominator_positive (data : Data) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x)) :
    Γ ⊢[PRAAx] le one (sourceDenominator data x) :=
  positive_product _ _ (positive_product _ _ (common_positive data x) (totient_positive _ hq))
    (GammaEulerMesh.factorial_positive _)

/-- The actual source growth and both independently paid moment
allowances give the favorable row at the common clearing scale. -/
theorem favorable_cutoff_of_paid_source_caps (grid : Grid) (horizon : PTm 1) (f g : Data)
    (x b T Pf Cf Pg Cg Bf Bg Gf Gg : PTm n)
    (hf : Γ ⊢[PRAAx] matchingParameters grid horizon f x)
    (hg : Γ ⊢[PRAAx] matchingParameters grid horizon g x)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hN : Γ ⊢[PRAAx] le (scalarAt grid.denominator x+scalarAt grid.denominator x) (scalarAt horizon x))
    (hCut : Γ ⊢[PRAAx] le (scalarAt horizon x) (scalarAt grid.denominator x*T))
    (ha : Γ ⊢[PRAAx] le two (scalarAt grid.scale x))
    (hUpos : Γ ⊢[PRAAx] le one (scalarAt grid.multiplier x))
    (hk : Γ ⊢[PRAAx] scalarAt grid.order x ≐ order b)
    (hc : Γ ⊢[PRAAx] le (scalarAt grid.place x) (scalarAt grid.multiplier x*pw (scalarAt grid.scale x) (num 12)))
    (hqf : Γ ⊢[PRAAx] le one (scalarAt f.arithmetic.modulus x))
    (hqg : Γ ⊢[PRAAx] le one (scalarAt g.arithmetic.modulus x))
    (capsf : Γ ⊢[PRAAx] massCaps f x Pf Cf) (capsg : Γ ⊢[PRAAx] massCaps g x Pg Cg)
    (floorf : Γ ⊢[PRAAx] le (Pf+Cf+pw (scalarAt grid.scale x) (num 3)*T) (scalarAt grid.denominator x))
    (floorg : Γ ⊢[PRAAx] le (Pg+Cg+pw (scalarAt grid.scale x) (num 3)*T) (scalarAt grid.denominator x))
    (dirF : Γ ⊢[PRAAx] le (positiveMoment f x) (negativeMoment f x+Bf))
    (dirG : Γ ⊢[PRAAx] le (negativeMoment g x) (positiveMoment g x+Bg)) :
    let geo := originalGrid (withSourceGrowth grid f g) horizon f g
    let N := scalarAt horizon x
    let a := scalarAt grid.scale x
    let S := scalarAt grid.denominator x
    let K := scalarAt grid.order x
    let U := scalarAt grid.multiplier x
    let c := scalarAt grid.place x
    let Zf := sourceDenominator f x
    let Zg := sourceDenominator g x
    let Z := Zf+Zg
    let m := centralScale S N K
    let j := geo.favorableIndex N x
    let t := pw a (num 3)*j
    (Γ ⊢[PRAAx] U*(S*Z) ≐ scalarAt grid.tolerance x*pw a b) →
    (Γ ⊢[PRAAx] le Bf ((S*m)*(Zf*Gf))) →
    (Γ ⊢[PRAAx] le Bg ((S*m)*(Zg*Gg))) →
    (Γ ⊢[PRAAx] lt (Gf+Gg+two*(num 18*tailCoefficient K)) a) →
    (Γ ⊢[PRAAx] lt j N ⋏ (le one S ⋏ ((le (pw a (num 2)*S) t ⋏ le t (pw a (num 4)*S)) ⋏
      le (U*inst2 (sourcePos f) j x+c*inst2 (sourceNeg g) j x)
        (U*inst2 (sourceNeg f) j x+c*inst2 (sourcePos g) j x+scalarAt grid.tolerance x)))) := by
  intro geo N a S K U c Zf Zg Z m j t hU payF payG threshold
  let grd := withSourceGrowth grid f g
  have hz : Γ ⊢[PRAAx] le one Z := le_trans (source_denominator_positive f x hqf) (le_add_right Zf Zg)
  have price : Γ ⊢[PRAAx] le (scalarAt grd.growth x) (Z*one) := by
    change Γ ⊢[PRAAx] le (scalarAt (sourceGrowth f g) x) (Z*one)
    rw [source_growth_at]
    exact le_congr (.eqRefl _) (Common.mul_one_right Z).eqSymm (le_refl Z)
  have growth := original_window_growth_of_source_caps grid horizon f g x T Pf Cf Pg Cg
    hf hg hCut hqf hqg capsf capsg floorf floorg
  have pay := combine_source_allowances S m Zf Zg Bf Bg Gf Gg payF payG
  have small : Γ ⊢[PRAAx] lt (Gf+Gg+two*one*(num 18*tailCoefficient K)) a :=
    lt_congr (congrAdd (.eqRefl _) (congrMul (Common.mul_one_right two).eqSymm (.eqRefl _))) (.eqRefl _) threshold
  exact favorable_original_cutoff_scaled grd horizon f g x b Bf Bg Z one (Gf+Gg)
    hf hg hS hN ha hz price hUpos hk hU hc dirF dirG growth pay small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeWindowGrowth
