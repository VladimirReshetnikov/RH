import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaCubicWindowPayment
import IPRADerivations.Core.BinderTactics

/-! The two original centered integer programs give the actual four
signed columns of the geometric prime window. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeWindow

open_ipra
open CenteredGeometricPrimeMoment (Data negativeMoment positiveMoment)
open CenteredGeometricPrimeSource (original_source_moments sourceNeg sourcePos)
open SignedGammaGeometricMoments (geometric_moment_gap_at_threshold geometric_tail_mass_bound tailCoefficient)
open SignedGammaGeometricWeights (central_mass centralScale geometricGrid weight)
open SignedGammaMomentBudget (componentMoment grid_moment_gap_scaled order tailMass)
open SignedGammaWindow (kernelWeight)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- Keep the window geometry and insert both exact original
signed integer columns. -/
def originalColumns (grid : Grid) (f g : Data) : Grid :=
  { grid with fpos := sourcePos f, fneg := sourceNeg f, gpos := sourcePos g, gneg := sourceNeg g }

def originalGrid (grid : Grid) (horizon : PTm 1) (f g : Data) : Grid :=
  geometricGrid (originalColumns grid f g) horizon

/-- The component moment depends on these four scalar evaluations of
the source geometry and the cutoff. -/
def matchingParameters (grid : Grid) (horizon : PTm 1) (data : Data) (x : PTm n) : Fm PTm n :=
  (scalarAt grid.scale x ≐ scalarAt data.grid.scale x) ⋏
  (scalarAt grid.denominator x ≐ scalarAt data.grid.denominator x) ⋏
  (scalarAt grid.order x ≐ scalarAt data.grid.order x) ⋏
  (scalarAt horizon x ≐ scalarAt data.horizon x)

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (t : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt t x) = scalarAt t (Syn.subst σ x) := by
  simp only [scalarAt, Syn.subst_subst]

private def weighted (grid : Grid) (horizon : PTm 1) (f : PTm 2) : PTm 2 :=
  let x := var 1
  let i := var 0
  let a := scalarAt grid.scale x
  let S := scalarAt grid.denominator x
  let K := scalarAt grid.order x
  let N := scalarAt horizon x
  f*(pw a K*kernelWeight i S K (weight i S N))

private theorem weighted_at (grid : Grid) (horizon : PTm 1) (f : PTm 2) (i x : PTm n) :
    let a := scalarAt grid.scale x
    let S := scalarAt grid.denominator x
    let K := scalarAt grid.order x
    let N := scalarAt horizon x
    inst2 (weighted grid horizon f) i x =
      inst2 f i x*(pw a K*kernelWeight i S K (weight i S N)) := by
  simp only [weighted, inst2, weight, kernelWeight, PTm.subst_mul, PTm.subst_monus,
    PTm.subst_num, PTm.subst_succ, subst_scalarAt, pw, subst_ap2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Clear the original coarse denominator in one literal source
column, before applying the geometric weight. -/
def coarseScaledColumn (grid : Grid) (f : PTm 2) : PTm 2 := scalarAt grid.denominator (var 1)*f

theorem coarse_scaled_column_at (grid : Grid) (f : PTm 2) (i x : PTm n) :
    inst2 (coarseScaledColumn grid f) i x = scalarAt grid.denominator x*inst2 f i x := by
  simp only [coarseScaledColumn, inst2, PTm.subst_mul, subst_scalarAt, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The original coarse clearing multiplies the geometric moment by
the same common integer. -/
theorem component_moment_of_coarse_scaled_column (grid : Grid) (horizon : PTm 1) (f : PTm 2) (x : PTm n) :
    let N := scalarAt horizon x
    Γ ⊢[PRAAx] componentMoment (geometricGrid grid horizon) (coarseScaledColumn grid f) N x ≐
      scalarAt grid.denominator x*componentMoment (geometricGrid grid horizon) f N x := by
  intro N
  let p := weighted grid horizon (coarseScaledColumn grid f)
  let q := weighted grid horizon f
  let a := scalarAt grid.denominator x
  change Γ ⊢[PRAAx] ap2 (sumF p) N x ≐ a*ap2 (sumF q) N x
  apply sum_scale_bounded
  ipra_enter [index] using [a, subst_scalarAt]
  rw [show p = weighted grid horizon (coarseScaledColumn grid f) from rfl, show q = weighted grid horizon f from rfl,
    weighted_at, weighted_at, coarse_scaled_column_at]
  ipra_ring

/-- Transport the exact weighted moment using only the matching
parameters of the two geometric grids. -/
theorem component_moment_of_matching_parameters (grid : Grid) (horizon : PTm 1)
    (data : Data) (f : PTm 2) (x : PTm n) (h : Γ ⊢[PRAAx] matchingParameters grid horizon data x) :
    Γ ⊢[PRAAx] componentMoment (geometricGrid grid horizon) f (scalarAt horizon x) x ≐
      componentMoment (geometricGrid data.grid data.horizon) f (scalarAt data.horizon x) x := by
  let N := scalarAt horizon x
  let N' := scalarAt data.horizon x
  let p := weighted grid horizon f
  let q := weighted data.grid data.horizon f
  have hn : Γ ⊢[PRAAx] N ≐ N' := h.andE₂.andE₂.andE₂
  have ha : Γ ⊢[PRAAx] scalarAt grid.scale x ≐ scalarAt data.grid.scale x := h.andE₁
  have hs : Γ ⊢[PRAAx] scalarAt grid.denominator x ≐ scalarAt data.grid.denominator x := h.andE₂.andE₁
  have hk : Γ ⊢[PRAAx] scalarAt grid.order x ≐ scalarAt data.grid.order x := h.andE₂.andE₂.andE₁
  change Γ ⊢[PRAAx] ap2 (sumF p) N x ≐ ap2 (sumF q) N' x
  refine (sum_congr_bounded p q x x N ?_).eqTrans (congrAp2 (sumF q) hn (.eqRefl x))
  ipra_enter [index] with [ha,hs,hk,hn] using [subst_scalarAt, N, N']
  let i : PTm (n+1) := var 0
  let y := Syn.shift x
  let S := scalarAt grid.denominator y
  let S' := scalarAt data.grid.denominator y
  let K := scalarAt grid.order y
  let K' := scalarAt data.grid.order y
  let B := scalarAt horizon y
  let B' := scalarAt data.horizon y
  let Δ := lt i (scalarAt horizon y) :: Γ.map Fm.shift
  have hweight : Δ ⊢[PRAAx] weight i S B ≐ weight i S' B' :=
    congrMul (congrMul (.eqRefl _) (congrAp2 powF (.eqRefl i) hs))
      (congrAp2 powF (congrMonus hn (.eqRefl i)) (congrSucc hs))
  have hkernel : Δ ⊢[PRAAx] kernelWeight i S K (weight i S B) ≐ kernelWeight i S' K' (weight i S' B') :=
    congrMul (congrMul (congrAp2 powF hk (.eqRefl i)) (congrAp2 powF hk hs)) hweight
  change Δ ⊢[PRAAx] inst2 (weighted grid horizon f) i y ≐ inst2 (weighted data.grid data.horizon f) i y
  rw [weighted_at, weighted_at]
  exact congrMul (.eqRefl _) (congrMul (congrAp2 powF hk ha) hkernel)

/-- Read all four original natural moments on the constructed
geometric window. -/
theorem original_window_columns (grid : Grid) (horizon : PTm 1) (f g : Data) (x : PTm n)
    (hf : Γ ⊢[PRAAx] matchingParameters grid horizon f x)
    (hg : Γ ⊢[PRAAx] matchingParameters grid horizon g x) :
    let geo := originalGrid grid horizon f g
    let N := scalarAt horizon x
    Γ ⊢[PRAAx] (componentMoment geo geo.fpos N x ≐ positiveMoment f x) ⋏
      (componentMoment geo geo.fneg N x ≐ negativeMoment f x) ⋏
      (componentMoment geo geo.gpos N x ≐ positiveMoment g x) ⋏
      (componentMoment geo geo.gneg N x ≐ negativeMoment g x) := by
  intro geo N
  let grd := originalColumns grid f g
  have readF := original_source_moments (Γ := Γ) f x
  have readG := original_source_moments (Γ := Γ) g x
  have matchF : Γ ⊢[PRAAx] matchingParameters grd horizon f x := hf
  have matchG : Γ ⊢[PRAAx] matchingParameters grd horizon g x := hg
  exact .andI ((component_moment_of_matching_parameters grd horizon f (sourcePos f) x matchF).eqTrans readF.andE₁)
    (.andI ((component_moment_of_matching_parameters grd horizon f (sourceNeg f) x matchF).eqTrans readF.andE₂)
      (.andI ((component_moment_of_matching_parameters grd horizon g (sourcePos g) x matchG).eqTrans readG.andE₁)
        ((component_moment_of_matching_parameters grd horizon g (sourceNeg g) x matchG).eqTrans readG.andE₂)))

/-- The two actual centered comparisons and the geometric tail budget
give a strict gap between the concrete prime-window columns. -/
theorem original_window_gap (grid : Grid) (horizon : PTm 1) (f g : Data) (x b Bf Bg W : PTm n)
    (hf : Γ ⊢[PRAAx] matchingParameters grid horizon f x)
    (hg : Γ ⊢[PRAAx] matchingParameters grid horizon g x)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hN : Γ ⊢[PRAAx] le (scalarAt grid.denominator x+scalarAt grid.denominator x) (scalarAt horizon x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hUpos : Γ ⊢[PRAAx] le one (scalarAt grid.multiplier x))
    (hk : Γ ⊢[PRAAx] scalarAt grid.order x ≐ order b)
    (hU : Γ ⊢[PRAAx] scalarAt grid.multiplier x*scalarAt grid.denominator x ≐
      scalarAt grid.tolerance x*pw (scalarAt grid.scale x) b)
    (hc : Γ ⊢[PRAAx] le (scalarAt grid.place x) (scalarAt grid.multiplier x*pw (scalarAt grid.scale x) (num 12)))
    (dirF : Γ ⊢[PRAAx] le (positiveMoment f x) (negativeMoment f x+Bf))
    (dirG : Γ ⊢[PRAAx] le (negativeMoment g x) (positiveMoment g x+Bg)) :
    let geo := originalGrid grid horizon f g
    let S := scalarAt grid.denominator x
    let N := scalarAt horizon x
    let K := scalarAt grid.order x
    (Γ ⊢[PRAAx] le (Bf+Bg) (S*centralScale S N K*W)) →
    (Γ ⊢[PRAAx] lt (W+two*scalarAt grid.growth x*(num 18*tailCoefficient K)) (scalarAt grid.scale x)) →
    (Γ ⊢[PRAAx] lt (ap2 (sumF geo.paidColumn) N x) (ap2 (sumF geo.targetColumn) N x)) := by
  intro geo S N K pay threshold
  have read := original_window_columns grid horizon f g x hf hg
  have paidF := le_congr read.andE₁.eqSymm (congrAdd read.andE₂.andE₁.eqSymm (.eqRefl Bf)) dirF
  have paidG := le_congr read.andE₂.andE₂.andE₂.eqSymm (congrAdd read.andE₂.andE₂.andE₁.eqSymm (.eqRefl Bg)) dirG
  exact geometric_moment_gap_at_threshold (originalColumns grid f g) horizon x b Bf Bg W
    hS hN ha hUpos hk hU hc paidF paidG pay threshold

/-- The original window selects a favorable cutoff with the claimed
location and signed comparison on the actual centered integer
programs. -/
theorem favorable_original_cutoff (grid : Grid) (horizon : PTm 1) (f g : Data) (x b Bf Bg W : PTm n)
    (hf : Γ ⊢[PRAAx] matchingParameters grid horizon f x)
    (hg : Γ ⊢[PRAAx] matchingParameters grid horizon g x)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hN : Γ ⊢[PRAAx] le (scalarAt grid.denominator x+scalarAt grid.denominator x) (scalarAt horizon x))
    (ha : Γ ⊢[PRAAx] le two (scalarAt grid.scale x))
    (hUpos : Γ ⊢[PRAAx] le one (scalarAt grid.multiplier x))
    (hk : Γ ⊢[PRAAx] scalarAt grid.order x ≐ order b)
    (hU : Γ ⊢[PRAAx] scalarAt grid.multiplier x*scalarAt grid.denominator x ≐
      scalarAt grid.tolerance x*pw (scalarAt grid.scale x) b)
    (hc : Γ ⊢[PRAAx] le (scalarAt grid.place x) (scalarAt grid.multiplier x*pw (scalarAt grid.scale x) (num 12)))
    (dirF : Γ ⊢[PRAAx] le (positiveMoment f x) (negativeMoment f x+Bf))
    (dirG : Γ ⊢[PRAAx] le (negativeMoment g x) (positiveMoment g x+Bg)) :
    let geo := originalGrid grid horizon f g
    let N := scalarAt horizon x
    let a := scalarAt grid.scale x
    let S := scalarAt grid.denominator x
    let K := scalarAt grid.order x
    let U := scalarAt grid.multiplier x
    let c := scalarAt grid.place x
    let j := geo.favorableIndex N x
    let t := pw a (num 3)*j
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ geo.growthAt (var 0) (Syn.shift x))) →
    (Γ ⊢[PRAAx] le (Bf+Bg) (S*centralScale S N K*W)) →
    (Γ ⊢[PRAAx] lt (W+two*scalarAt grid.growth x*(num 18*tailCoefficient K)) a) →
    (Γ ⊢[PRAAx] lt j N ⋏ (le one S ⋏ ((le (pw a (num 2)*S) t ⋏ le t (pw a (num 4)*S)) ⋏
      le (U*inst2 (sourcePos f) j x+c*inst2 (sourceNeg g) j x)
        (U*inst2 (sourceNeg f) j x+c*inst2 (sourcePos g) j x+scalarAt grid.tolerance x)))) := by
  intro geo N a S K U c j t growth pay threshold
  have ha' : Γ ⊢[PRAAx] le one a := le_trans (le_succ_self one) ha
  have gap := original_window_gap grid horizon f g x b Bf Bg W
    hf hg hS hN ha' hUpos hk hU hc dirF dirG pay threshold
  exact geo.favorable_cutoff_of_moment_gap N x ha hS growth gap

/-- Cancel the common raw clearing scale from the moment charges
and geometric tails on a window with arbitrary source columns. -/
theorem geometric_window_gap_with_clearing (grid : Grid) (horizon : PTm 1) (x b Bf Bg Z C W : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hN : Γ ⊢[PRAAx] le (scalarAt grid.denominator x+scalarAt grid.denominator x) (scalarAt horizon x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hZ : Γ ⊢[PRAAx] le one Z) (hC : Γ ⊢[PRAAx] le (scalarAt grid.growth x) (Z*C))
    (hUpos : Γ ⊢[PRAAx] le one (scalarAt grid.multiplier x))
    (hk : Γ ⊢[PRAAx] scalarAt grid.order x ≐ order b)
    (hU : Γ ⊢[PRAAx] scalarAt grid.multiplier x*(scalarAt grid.denominator x*Z) ≐
      scalarAt grid.tolerance x*pw (scalarAt grid.scale x) b)
    (hc : Γ ⊢[PRAAx] le (scalarAt grid.place x) (scalarAt grid.multiplier x*pw (scalarAt grid.scale x) (num 12))) :
    let geo := geometricGrid grid horizon
    let S := scalarAt grid.denominator x
    let N := scalarAt horizon x
    let K := scalarAt grid.order x
    (Γ ⊢[PRAAx] le (componentMoment geo geo.fpos N x) (componentMoment geo geo.fneg N x+Bf)) →
    (Γ ⊢[PRAAx] le (componentMoment geo geo.gneg N x) (componentMoment geo geo.gpos N x+Bg)) →
    (Γ ⊢[PRAAx] le (Bf+Bg) ((S*Z)*centralScale S N K*W)) →
    (Γ ⊢[PRAAx] lt (W+two*C*(num 18*tailCoefficient K)) (scalarAt grid.scale x)) →
    (Γ ⊢[PRAAx] lt (ap2 (sumF geo.paidColumn) N x) (ap2 (sumF geo.targetColumn) N x)) := by
  intro geo S N K paidF paidG pay threshold
  let J := num 18*tailCoefficient K
  let D := S*Z
  let m := centralScale S N K
  have scaledTail : Γ ⊢[PRAAx] tailCoefficient K*(pw S (succ (K+K))*(num 18*S*pw (succ S) N)) ≐ S*m*J := by
    dsimp only [m, centralScale, J]
    ipra_lc 𝔞 (tailCoefficient K) * 𝔞 (num 18*S*pw (succ S) N) * natEq (pw_succ S (K+K))
  have tail : Γ ⊢[PRAAx] le (tailMass geo N x) (S*m*J) :=
    le_congr (.eqRefl _) scaledTail (geometric_tail_mass_bound grid horizon x hS)
  have hm : Γ ⊢[PRAAx] le one m := Common.one_le_mul _ _
    (Common.one_le_mul _ _ hS (pw_one_le hS (K+K))) (pw_one_le (Common.one_le_succ S) N)
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ hS hZ
  have hDm := Common.one_le_mul _ _ hD hm
  have growth : Γ ⊢[PRAAx] le (two*scalarAt geo.growth x*tailMass geo N x) ((two*(Z*C))*(S*m*J)) :=
    Common.mul_le_mul (mul_le_mul_left two hC) tail
  have pressure : Γ ⊢[PRAAx] le
      (Bf+Bg+two*scalarAt geo.growth x*tailMass geo N x) (D*m*(W+two*C*J)) :=
    le_congr (.eqRefl _) (by unfold D; ipra_ring) (add_le_add₂ pay growth)
  have strict := lt_of_le_of_lt pressure (Order.mul_lt_mul_left hDm threshold)
  exact grid_moment_gap_scaled geo N x b D Bf Bg m ha hUpos hk hU hc paidF paidG
    (central_mass grid horizon x hS hN) strict

/-- The original raw source denominators can be included in the
window tolerance. Their common scale cancels from both the moment
allowance and the geometric tails. -/
theorem original_window_gap_scaled (grid : Grid) (horizon : PTm 1) (f g : Data) (x b Bf Bg Z C W : PTm n)
    (hf : Γ ⊢[PRAAx] matchingParameters grid horizon f x)
    (hg : Γ ⊢[PRAAx] matchingParameters grid horizon g x)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hN : Γ ⊢[PRAAx] le (scalarAt grid.denominator x+scalarAt grid.denominator x) (scalarAt horizon x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hZ : Γ ⊢[PRAAx] le one Z) (hC : Γ ⊢[PRAAx] le (scalarAt grid.growth x) (Z*C))
    (hUpos : Γ ⊢[PRAAx] le one (scalarAt grid.multiplier x))
    (hk : Γ ⊢[PRAAx] scalarAt grid.order x ≐ order b)
    (hU : Γ ⊢[PRAAx] scalarAt grid.multiplier x*(scalarAt grid.denominator x*Z) ≐
      scalarAt grid.tolerance x*pw (scalarAt grid.scale x) b)
    (hc : Γ ⊢[PRAAx] le (scalarAt grid.place x) (scalarAt grid.multiplier x*pw (scalarAt grid.scale x) (num 12)))
    (dirF : Γ ⊢[PRAAx] le (positiveMoment f x) (negativeMoment f x+Bf))
    (dirG : Γ ⊢[PRAAx] le (negativeMoment g x) (positiveMoment g x+Bg)) :
    let geo := originalGrid grid horizon f g
    let S := scalarAt grid.denominator x
    let N := scalarAt horizon x
    let K := scalarAt grid.order x
    (Γ ⊢[PRAAx] le (Bf+Bg) ((S*Z)*centralScale S N K*W)) →
    (Γ ⊢[PRAAx] lt (W+two*C*(num 18*tailCoefficient K)) (scalarAt grid.scale x)) →
    (Γ ⊢[PRAAx] lt (ap2 (sumF geo.paidColumn) N x) (ap2 (sumF geo.targetColumn) N x)) := by
  intro geo S N K pay threshold
  let grd := originalColumns grid f g
  have read := original_window_columns grid horizon f g x hf hg
  have paidF := le_congr read.andE₁.eqSymm (congrAdd read.andE₂.andE₁.eqSymm (.eqRefl Bf)) dirF
  have paidG := le_congr read.andE₂.andE₂.andE₂.eqSymm (congrAdd read.andE₂.andE₂.andE₁.eqSymm (.eqRefl Bg)) dirG
  exact geometric_window_gap_with_clearing grd horizon x b Bf Bg Z C W
    hS hN ha hZ hC hUpos hk hU hc paidF paidG pay threshold

/-- The bounded search gives the literal prime-window comparison
with tolerance measured at the additional cleared source scale. -/
theorem favorable_original_cutoff_scaled (grid : Grid) (horizon : PTm 1) (f g : Data)
    (x b Bf Bg Z C W : PTm n)
    (hf : Γ ⊢[PRAAx] matchingParameters grid horizon f x)
    (hg : Γ ⊢[PRAAx] matchingParameters grid horizon g x)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hN : Γ ⊢[PRAAx] le (scalarAt grid.denominator x+scalarAt grid.denominator x) (scalarAt horizon x))
    (ha : Γ ⊢[PRAAx] le two (scalarAt grid.scale x))
    (hZ : Γ ⊢[PRAAx] le one Z) (hC : Γ ⊢[PRAAx] le (scalarAt grid.growth x) (Z*C))
    (hUpos : Γ ⊢[PRAAx] le one (scalarAt grid.multiplier x))
    (hk : Γ ⊢[PRAAx] scalarAt grid.order x ≐ order b)
    (hU : Γ ⊢[PRAAx] scalarAt grid.multiplier x*(scalarAt grid.denominator x*Z) ≐
      scalarAt grid.tolerance x*pw (scalarAt grid.scale x) b)
    (hc : Γ ⊢[PRAAx] le (scalarAt grid.place x) (scalarAt grid.multiplier x*pw (scalarAt grid.scale x) (num 12)))
    (dirF : Γ ⊢[PRAAx] le (positiveMoment f x) (negativeMoment f x+Bf))
    (dirG : Γ ⊢[PRAAx] le (negativeMoment g x) (positiveMoment g x+Bg)) :
    let geo := originalGrid grid horizon f g
    let N := scalarAt horizon x
    let a := scalarAt grid.scale x
    let S := scalarAt grid.denominator x
    let K := scalarAt grid.order x
    let U := scalarAt grid.multiplier x
    let c := scalarAt grid.place x
    let j := geo.favorableIndex N x
    let t := pw a (num 3)*j
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ geo.growthAt (var 0) (Syn.shift x))) →
    (Γ ⊢[PRAAx] le (Bf+Bg) ((S*Z)*centralScale S N K*W)) →
    (Γ ⊢[PRAAx] lt (W+two*C*(num 18*tailCoefficient K)) a) →
    (Γ ⊢[PRAAx] lt j N ⋏ (le one S ⋏ ((le (pw a (num 2)*S) t ⋏ le t (pw a (num 4)*S)) ⋏
      le (U*inst2 (sourcePos f) j x+c*inst2 (sourceNeg g) j x)
        (U*inst2 (sourceNeg f) j x+c*inst2 (sourcePos g) j x+scalarAt grid.tolerance x)))) := by
  intro geo N a S K U c j t growth pay threshold
  have ha' : Γ ⊢[PRAAx] le one a := le_trans (le_succ_self one) ha
  have gap := original_window_gap_scaled grid horizon f g x b Bf Bg Z C W
    hf hg hS hN ha' hZ hC hUpos hk hU hc dirF dirG pay threshold
  exact geo.favorable_cutoff_of_moment_gap N x ha hS growth gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeWindow
