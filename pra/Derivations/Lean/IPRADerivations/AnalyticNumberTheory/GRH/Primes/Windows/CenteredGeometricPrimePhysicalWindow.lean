import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeWindowGrowth
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowPointwiseGrowth

/-! Clear S on the original literal centered columns before applying
the geometric window. The window tolerance then has no residual S
after the selected row is read back. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimePhysicalWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMass (normalized_total_mass_of_rows sourceMassRows)
open CenteredGeometricPrimeModel (sourceDenominator)
open CenteredGeometricPrimeModelGuard (common_positive scaledDenominator totient_positive)
open CenteredGeometricPrimeMoment (Data negativeMoment positiveMoment)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open CenteredGeometricPrimeWindow (coarseScaledColumn coarse_scaled_column_at
  component_moment_of_coarse_scaled_column geometric_window_gap_with_clearing
  matchingParameters originalColumns original_window_columns)
open CenteredGeometricPrimeWindowGrowth (combine_source_allowances sourceGrowth source_growth_at subst_sourceDenominator)
open GaussianRationalHorner (positive_product)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderWindowPointwiseGrowth (original_row_linear_growth)
open SignedGammaGeometricMoments (tailCoefficient)
open SignedGammaGeometricTotalAmplitude (totalAmplitude)
open SignedGammaGeometricWeights (centralScale geometricGrid)
open SignedGammaMomentBudget (componentMoment order)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def physicalColumns (grid : Grid) (f g : Data) : Grid :=
  { grid with
    fpos := coarseScaledColumn grid (sourcePos f), fneg := coarseScaledColumn grid (sourceNeg f)
    gpos := coarseScaledColumn grid (sourcePos g), gneg := coarseScaledColumn grid (sourceNeg g) }

def physicalGrid (grid : Grid) (horizon : PTm 1) (f g : Data) : Grid :=
  geometricGrid (physicalColumns grid f g) horizon

/-- The four window moments read the original moment columns with
the exact common coarse clearing. -/
theorem physical_window_columns (grid : Grid) (horizon : PTm 1) (f g : Data) (x : PTm n)
    (hf : Γ ⊢[PRAAx] matchingParameters grid horizon f x)
    (hg : Γ ⊢[PRAAx] matchingParameters grid horizon g x) :
    let geo := physicalGrid grid horizon f g
    let N := scalarAt horizon x
    let S := scalarAt grid.denominator x
    Γ ⊢[PRAAx] (componentMoment geo geo.fpos N x ≐ S*positiveMoment f x) ⋏
      (componentMoment geo geo.fneg N x ≐ S*negativeMoment f x) ⋏
      (componentMoment geo geo.gpos N x ≐ S*positiveMoment g x) ⋏
      (componentMoment geo geo.gneg N x ≐ S*negativeMoment g x) := by
  intro geo N S
  let grd := originalColumns grid f g
  have raw := original_window_columns grid horizon f g x hf hg
  have read (body : PTm 2) : Γ ⊢[PRAAx] componentMoment geo (coarseScaledColumn grid body) N x ≐
      S*componentMoment (geometricGrid grd horizon) body N x :=
    component_moment_of_coarse_scaled_column grd horizon body x
  exact .andI ((read (sourcePos f)).eqTrans (congrMul (.eqRefl _) raw.andE₁))
    (.andI ((read (sourceNeg f)).eqTrans (congrMul (.eqRefl _) raw.andE₂.andE₁))
      (.andI ((read (sourcePos g)).eqTrans (congrMul (.eqRefl _) raw.andE₂.andE₂.andE₁))
        ((read (sourceNeg g)).eqTrans (congrMul (.eqRefl _) raw.andE₂.andE₂.andE₂))))

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (f : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt f x) = scalarAt f (Syn.subst σ x) := by
  simp only [scalarAt, Syn.subst_subst]

def linearSourceCaps (data : Data) (x C : PTm n) : Fm PTm n :=
  let Z := scalarAt (lastCutoff data.grid data.horizon) x
  let m := scalarAt data.arithmetic.mesh x
  let L := scalarAt data.arithmetic.horizon x
  let F := fact L
  le one (scalarAt data.arithmetic.modulus x) ⋏ le one m ⋏ le (m*Z) L ⋏
    le (m*pw two (two*(two*Z))) L ⋏
    le (scalarAt data.centerNeg x+scalarAt data.centerPos x) (F*C) ⋏
    le (scalarAt data.grid.denominator x*scalarAt data.logSlope x) (pw (scalarAt data.grid.scale x) (num 3)*F)

ipra_subst linearSourceCaps [subst_scalarAt, fact, pw, subst_ap2]

def linearSourceRows (data : Data) (x C : PTm n) : Fm PTm n :=
  let y := Syn.shift x
  let i : PTm (n+1) := var 0
  let s := scalarAt data.grid.denominator y
  let a := pw (scalarAt data.grid.scale y) (num 3)
  Fm.all (lt i (scalarAt data.horizon y) ⟶
    le (s*(inst2 (sourcePos data) i y+inst2 (sourceNeg data) i y))
      (sourceDenominator data y*((num 17+Syn.shift C)*(s+a*i))))

/-- The pointwise normalized source bound holds throughout the exact
finite row domain. -/
theorem linear_source_rows (data : Data) (x C : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (caps : Γ ⊢[PRAAx] linearSourceCaps data x C) :
    Γ ⊢[PRAAx] linearSourceRows data x C := by
  ipra_enter [hi] with [hS,caps] using [linearSourceRows, subst_scalarAt, subst_linearSourceCaps]
  exact original_row_linear_growth data (var 0) (Syn.shift x) (Syn.shift C) hS (le_of_lt hi)
    caps.andE₁ caps.andE₂.andE₁ caps.andE₂.andE₂.andE₁ caps.andE₂.andE₂.andE₂.andE₁
    caps.andE₂.andE₂.andE₂.andE₂.andE₁ caps.andE₂.andE₂.andE₂.andE₂.andE₂

def linearMassCap (A T C : PTm n) : PTm n := A*T*((num 17+C)*(one+A*T))

/-- The same linear source rows that pay the physical window give
a quadratic normalized mass cap in the cutoff ratio. -/
theorem normalized_total_mass_of_linear_rows (data : Data) (x T C : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hN : Γ ⊢[PRAAx] le (scalarAt data.horizon x) (scalarAt data.grid.denominator x*T))
    (rows : Γ ⊢[PRAAx] linearSourceRows data x C) :
    let A := pw (scalarAt data.grid.scale x) (num 3)
    let W := totalAmplitude data.grid data.horizon (sourcePos data) x+
      totalAmplitude data.grid data.horizon (sourceNeg data) x
    Γ ⊢[PRAAx] le (A*W) (linearMassCap A T C*scaledDenominator data x) := by
  intro A W
  apply normalized_total_mass_of_rows data x T ((num 17+C)*(one+A*T)) hN
  ipra_enter [hi] with [hS,hN] using [sourceMassRows, A, subst_scalarAt, subst_sourceDenominator]
  let y := Syn.shift x
  let i : PTm (n+1) := var 0
  let S := scalarAt data.grid.denominator y
  let A' := pw (scalarAt data.grid.scale y) (num 3)
  let C' := Syn.shift C
  let T' := Syn.shift T
  let Z := sourceDenominator data y
  let Δ := lt i (scalarAt data.horizon y) :: Γ.map Fm.shift
  have row : Δ ⊢[PRAAx] le (S*(inst2 (sourcePos data) i y+inst2 (sourceNeg data) i y))
      (Z*((num 17+C')*(S+A'*i))) :=
    .impE rows.allOpen.wk hi
  have indexBound : Δ ⊢[PRAAx] le i (S*T') := le_trans (le_of_lt hi) hN
  have displacement : Δ ⊢[PRAAx] le (S+A'*i) (S*(one+A'*T')) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left S (mul_le_mul_left A' indexBound))
  have bound := le_trans row (mul_le_mul_left Z (mul_le_mul_left (num 17+C') displacement))
  have cleared : Δ ⊢[PRAAx] le (S*inst2 (sourcePos data+sourceNeg data) i y)
      (S*(Z*((num 17+C')*(one+A'*T')))) :=
    le_congr (by simp only [inst2, PTm.subst_add]; exact .eqRefl _) (by ipra_ring) bound
  have mass := Common.mul_cancel_le (show Δ ⊢[PRAAx] le one S from hS) cleared
  simpa only [Δ, i, y, Z, C', A', T', A, Syn.shift, PTm.subst_mul, PTm.subst_add, PTm.subst_num,
    PTm.subst_succ, PTm.subst_zero, subst_sourceDenominator, subst_scalarAt, pw, subst_ap2] using mass

private def gridLinearRows (grid : Grid) (horizon : PTm 1) (data : Data) (x C : PTm n) : Fm PTm n :=
  let y := Syn.shift x
  let i : PTm (n+1) := var 0
  let s := scalarAt grid.denominator y
  let a := pw (scalarAt grid.scale y) (num 3)
  Fm.all (lt i (scalarAt horizon y) ⟶
    le (s*(inst2 (sourcePos data) i y+inst2 (sourceNeg data) i y))
      (sourceDenominator data y*((num 17+Syn.shift C)*(s+a*i))))

private theorem grid_linear_rows (grid : Grid) (horizon : PTm 1) (data : Data) (x C : PTm n)
    (h : Γ ⊢[PRAAx] matchingParameters grid horizon data x)
    (rows : Γ ⊢[PRAAx] linearSourceRows data x C) :
    Γ ⊢[PRAAx] gridLinearRows grid horizon data x C := by
  have scale := h.andE₁
  have denom := h.andE₂.andE₁
  have cutoff := h.andE₂.andE₂.andE₂
  ipra_enter [index] with [scale,denom,cutoff] using [gridLinearRows, subst_scalarAt]
  let i : PTm (n+1) := var 0
  let y := Syn.shift x
  have localIndex := lt_congr (.eqRefl i) cutoff index
  have localBound := Prf.impE (Prf.allOpen rows).wk localIndex
  have left := congrMul denom.eqSymm (.eqRefl (inst2 (sourcePos data) i y+inst2 (sourceNeg data) i y))
  have right := congrMul (.eqRefl (sourceDenominator data y))
    (congrMul (.eqRefl (num 17+Syn.shift C))
      (congrAdd denom.eqSymm (congrMul (congrAp2 powF (.eqRefl (num 3)) scale.eqSymm) (.eqRefl i))))
  exact le_congr left right localBound

/-- Use the two center caps in the shared raw growth coefficient. -/
def withPhysicalGrowth (grid : Grid) (f g : Data) (cf cg : PTm 1) : Grid :=
  { grid with growth := sourceGrowth f g*(num 17+cf+cg) }

theorem physical_growth_at (grid : Grid) (f g : Data) (cf cg : PTm 1) (x : PTm n) :
    scalarAt (withPhysicalGrowth grid f g cf cg).growth x =
      (sourceDenominator f x+sourceDenominator g x)*(num 17+scalarAt cf x+scalarAt cg x) := by
  change Syn.subst (fun _ => x) (sourceGrowth f g*(num 17+cf+cg)) = _
  simp only [PTm.subst_mul, PTm.subst_add, PTm.subst_num]
  rw [show Syn.subst (fun _ => x) (sourceGrowth f g) =
    sourceDenominator f x+sourceDenominator g x from source_growth_at f g x]
  rfl

/-- The actual S-cleared window satisfies both signed growth
requirements using the pointwise arithmetic and charge estimates. -/
theorem physical_window_growth (grid : Grid) (horizon : PTm 1) (f g : Data) (cf cg : PTm 1) (x : PTm n)
    (hf : Γ ⊢[PRAAx] matchingParameters grid horizon f x)
    (hg : Γ ⊢[PRAAx] matchingParameters grid horizon g x)
    (fr : Γ ⊢[PRAAx] linearSourceRows f x (scalarAt cf x))
    (gr : Γ ⊢[PRAAx] linearSourceRows g x (scalarAt cg x)) :
    let geo := physicalGrid (withPhysicalGrowth grid f g cf cg) horizon f g
    let N := scalarAt horizon x
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ geo.growthAt (var 0) (Syn.shift x)) := by
  intro geo N
  have fGrid := grid_linear_rows grid horizon f x (scalarAt cf x) hf fr
  have gGrid := grid_linear_rows grid horizon g x (scalarAt cg x) hg gr
  ipra_enter [hi] using [N, subst_scalarAt]
  let i : PTm (n+1) := var 0
  let y := Syn.shift x
  let s := scalarAt grid.denominator y
  let a := pw (scalarAt grid.scale y) (num 3)
  let R := s+a*i
  let Zf := sourceDenominator f y
  let Zg := sourceDenominator g y
  let F := scalarAt cf y
  let G := scalarAt cg y
  let C := num 17+F+G
  let Δ := lt i (scalarAt horizon y) :: Γ.map Fm.shift
  have fCap : Δ ⊢[PRAAx] le (s*(inst2 (sourcePos f) i y+inst2 (sourceNeg f) i y)) (Zf*((num 17+F)*R)) := by
    have raw := Prf.impE (Prf.allOpen fGrid).wk hi
    change Δ ⊢[PRAAx] le (s*(inst2 (sourcePos f) i y+inst2 (sourceNeg f) i y))
      (Zf*((num 17+Syn.shift (scalarAt cf x))*R)) at raw
    rw [show Syn.shift (scalarAt cf x) = F from subst_scalarAt _ _ _] at raw
    exact raw
  have gCap : Δ ⊢[PRAAx] le (s*(inst2 (sourcePos g) i y+inst2 (sourceNeg g) i y)) (Zg*((num 17+G)*R)) := by
    have raw := Prf.impE (Prf.allOpen gGrid).wk hi
    change Δ ⊢[PRAAx] le (s*(inst2 (sourcePos g) i y+inst2 (sourceNeg g) i y))
      (Zg*((num 17+Syn.shift (scalarAt cg x))*R)) at raw
    rw [show Syn.shift (scalarAt cg x) = G from subst_scalarAt _ _ _] at raw
    exact raw
  have fPay : Δ ⊢[PRAAx] le (Zf*((num 17+F)*R)) ((Zf+Zg)*(C*R)) :=
    Common.mul_le_mul (le_add_right _ _) (mul_le_mul_right R (le_add_right _ _))
  have gPay : Δ ⊢[PRAAx] le (Zg*((num 17+G)*R)) ((Zf+Zg)*(C*R)) :=
    Common.mul_le_mul (le_add_left _ _) (mul_le_mul_right R
      (le_congr (.eqRefl _) (add_right_comm (num 17) G F) (le_add_right _ _)))
  have fFinal := le_trans (mul_le_mul_left s (le_add_left (inst2 (sourceNeg f) i y) (inst2 (sourcePos f) i y)))
    (le_trans fCap fPay)
  have gFinal := le_trans (mul_le_mul_left s (le_add_right (inst2 (sourcePos g) i y) (inst2 (sourceNeg g) i y)))
    (le_trans gCap gPay)
  change Δ ⊢[PRAAx] le (inst2 (coarseScaledColumn grid (sourceNeg f)) i y)
    (inst2 (coarseScaledColumn grid (sourcePos f)) i y+scalarAt (withPhysicalGrowth grid f g cf cg).growth y*R) ⋏
    le (inst2 (coarseScaledColumn grid (sourcePos g)) i y)
    (inst2 (coarseScaledColumn grid (sourceNeg g)) i y+scalarAt (withPhysicalGrowth grid f g cf cg).growth y*R)
  rw [physical_growth_at, coarse_scaled_column_at, coarse_scaled_column_at,
    coarse_scaled_column_at, coarse_scaled_column_at]
  have rearranged : Δ ⊢[PRAAx] (Zf+Zg)*(C*R) ≐ ((Zf+Zg)*C)*R := (mul_assoc _ _ _).eqSymm
  exact .andI (le_trans (le_congr (.eqRefl _) rearranged fFinal) (le_add_left _ _))
    (le_trans (le_congr (.eqRefl _) rearranged gFinal) (le_add_left _ _))

private theorem source_denominator_positive (data : Data) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x)) :
    Γ ⊢[PRAAx] le one (sourceDenominator data x) :=
  positive_product _ _ (positive_product _ _ (common_positive data x) (totient_positive _ hq))
    (GammaEulerMesh.factorial_positive _)

/-- The two exact centered moments yield a selected row of the
S-cleared physical window. The chart and growth coefficients are
both paid before clearing the common source scale. -/
theorem favorable_physical_cutoff (grid : Grid) (horizon : PTm 1) (f g : Data)
    (cf cg : PTm 1) (x b Bf Bg Gf Gg : PTm n)
    (hf : Γ ⊢[PRAAx] matchingParameters grid horizon f x)
    (hg : Γ ⊢[PRAAx] matchingParameters grid horizon g x)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hN : Γ ⊢[PRAAx] le (scalarAt grid.denominator x+scalarAt grid.denominator x) (scalarAt horizon x))
    (ha : Γ ⊢[PRAAx] le two (scalarAt grid.scale x))
    (hUpos : Γ ⊢[PRAAx] le one (scalarAt grid.multiplier x))
    (hk : Γ ⊢[PRAAx] scalarAt grid.order x ≐ order b)
    (hc : Γ ⊢[PRAAx] le (scalarAt grid.place x) (scalarAt grid.multiplier x*pw (scalarAt grid.scale x) (num 12)))
    (hqf : Γ ⊢[PRAAx] le one (scalarAt f.arithmetic.modulus x))
    (hqg : Γ ⊢[PRAAx] le one (scalarAt g.arithmetic.modulus x))
    (fr : Γ ⊢[PRAAx] linearSourceRows f x (scalarAt cf x))
    (gr : Γ ⊢[PRAAx] linearSourceRows g x (scalarAt cg x))
    (dirF : Γ ⊢[PRAAx] le (positiveMoment f x) (negativeMoment f x+Bf))
    (dirG : Γ ⊢[PRAAx] le (negativeMoment g x) (positiveMoment g x+Bg)) :
    let geo := physicalGrid (withPhysicalGrowth grid f g cf cg) horizon f g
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
    let C := num 17+scalarAt cf x+scalarAt cg x
    let j := geo.favorableIndex N x
    let t := pw a (num 3)*j
    (Γ ⊢[PRAAx] U*(S*Z) ≐ scalarAt grid.tolerance x*pw a b) →
    (Γ ⊢[PRAAx] le Bf (m*(Zf*Gf))) →
    (Γ ⊢[PRAAx] le Bg (m*(Zg*Gg))) →
    (Γ ⊢[PRAAx] lt (Gf+Gg+two*C*(num 18*tailCoefficient K)) a) →
    (Γ ⊢[PRAAx] lt j N ⋏ (le one S ⋏ ((le (pw a (num 2)*S) t ⋏ le t (pw a (num 4)*S)) ⋏
      le (U*(S*inst2 (sourcePos f) j x)+c*(S*inst2 (sourceNeg g) j x))
        (U*(S*inst2 (sourceNeg f) j x)+c*(S*inst2 (sourcePos g) j x)+scalarAt grid.tolerance x)))) := by
  intro geo N a S K U c Zf Zg Z m C j t hU payF payG threshold
  let grd := withPhysicalGrowth grid f g cf cg
  have hZ : Γ ⊢[PRAAx] le one Z := le_trans (le_add_right one one)
    (add_le_add₂ (source_denominator_positive f x hqf) (source_denominator_positive g x hqg))
  have ha' : Γ ⊢[PRAAx] le one a := le_trans (le_succ_self one) ha
  have price : Γ ⊢[PRAAx] le (scalarAt grd.growth x) (Z*C) := by
    change Γ ⊢[PRAAx] le (scalarAt (withPhysicalGrowth grid f g cf cg).growth x) (Z*C)
    rw [physical_growth_at]
    exact le_refl _
  have read := physical_window_columns grd horizon f g x hf hg
  have scaled (p q B : PTm n) (h : Γ ⊢[PRAAx] le p (q+B)) : Γ ⊢[PRAAx] le (S*p) (S*q+S*B) :=
    le_congr (.eqRefl _) (mul_add S q B) (mul_le_mul_left S h)
  have paidF := le_congr read.andE₁.eqSymm (congrAdd read.andE₂.andE₁.eqSymm (.eqRefl (S*Bf)))
    (scaled _ _ _ dirF)
  have paidG := le_congr read.andE₂.andE₂.andE₂.eqSymm (congrAdd read.andE₂.andE₂.andE₁.eqSymm (.eqRefl (S*Bg)))
    (scaled _ _ _ dirG)
  have pay := combine_source_allowances S m Zf Zg (S*Bf) (S*Bg) Gf Gg
    (le_congr (.eqRefl _) (mul_assoc S m _).eqSymm (mul_le_mul_left S payF))
    (le_congr (.eqRefl _) (mul_assoc S m _).eqSymm (mul_le_mul_left S payG))
  have gap := geometric_window_gap_with_clearing (physicalColumns grd f g) horizon x b (S*Bf) (S*Bg) Z C (Gf+Gg)
    hS hN ha' hZ price hUpos hk hU hc paidF paidG pay threshold
  have growth := physical_window_growth grid horizon f g cf cg x hf hg fr gr
  have found := geo.favorable_cutoff_of_moment_gap N x ha hS growth gap
  have readAt (body : PTm 2) : inst2 (coarseScaledColumn grd body) j x = S*inst2 body j x :=
    coarse_scaled_column_at grd body j x
  have selected := found.andE₂.andE₂.andE₂
  change Γ ⊢[PRAAx] le
    (U*inst2 (coarseScaledColumn grd (sourcePos f)) j x+c*inst2 (coarseScaledColumn grd (sourceNeg g)) j x)
    (U*inst2 (coarseScaledColumn grd (sourceNeg f)) j x+c*inst2 (coarseScaledColumn grd (sourcePos g)) j x+
      scalarAt grid.tolerance x) at selected
  rw [readAt, readAt, readAt, readAt] at selected
  exact .andI found.andE₁ (.andI found.andE₂.andE₁ (.andI found.andE₂.andE₂.andE₁ selected))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimePhysicalWindow
