import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeWindowSelector
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowSignedTransfer

/-! The exact physical window selects one ordinary integer cutoff
for the two fixed signed source remainders. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeIntegerWindow

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeModel (sourceDenominator)
open CenteredGeometricPrimeMoment (Data common negativeMoment positiveMoment)
open CenteredGeometricPrimePhysicalWindow (linearSourceRows physicalGrid withPhysicalGrowth)
open CenteredGeometricPrimeWindow (matchingParameters)
open CenteredGeometricPrimeWindowSelector (configured_physical_cutoff)
open CenteredGeometricPrimeWindowWeights (withPhysicalWeights)
open PrimeRemainderHarmonicBound (remainderDen remainderNeg remainderPos)
open PrimeRemainderWindowIntegerSmoothing (atCutoff)
open PrimeRemainderWindowFloorPayment (meshBudget)
open PrimeRemainderWindowRowCutoff (rowCutoff)
open PrimeRemainderWindowSignedTransfer (floorSourceReady selected_integer_remainders)
open SignedGammaGeometricMoments (tailCoefficient)
open SignedGammaGeometricWeights (centralScale)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def selectedIndex (grid : Grid) (H : PTm 1) (f g : Data) (b u c cf cg : PTm 1) (x : PTm n) : PTm n :=
  let w := withPhysicalWeights grid f g b u c
  let geo := physicalGrid (withPhysicalGrowth w f g cf cg) H f g
  geo.favorableIndex (scalarAt H x) x

def integerWindow (f g : Data) (x a b U V N : PTm n) : Fm PTm n :=
  let B := pw a b
  let y := pairT N x
  let df := atCutoff f.arithmetic
  let dg := atCutoff g.arithmetic
  let F := remainderDen df y
  let G := remainderDen dg y
  let P := remainderPos df y (scalarAt f.centerNeg x)
  let M := remainderNeg df y (scalarAt f.centerPos x)
  let R := remainderPos dg y (scalarAt g.centerNeg x)
  let S := remainderNeg dg y (scalarAt g.centerPos x)
  (le (pw two (pw a two)) N ⋏ le N (pw (num 9) (pw a (num 4)))) ⋏
    le (B*(U*G*P+V*F*S)) (B*(U*G*M+V*F*R)+(num 3*U+two*V)*F*G)

/-- The two paid directions select an actual integer cutoff with the
original signed remainder bound and both physical endpoint bounds. -/
theorem indexed_integer_window_of_paid_moments (grid : Grid) (H : PTm 1) (f g : Data)
    (b u c cf cg : PTm 1) (x Bf Bg : PTm n)
    (hf : Γ ⊢[PRAAx] matchingParameters (withPhysicalWeights grid f g b u c) H f x)
    (hg : Γ ⊢[PRAAx] matchingParameters (withPhysicalWeights grid f g b u c) H g x)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hN : Γ ⊢[PRAAx] le (scalarAt grid.denominator x+scalarAt grid.denominator x) (scalarAt H x))
    (ha : Γ ⊢[PRAAx] le (scalarAt b x+num 8) (scalarAt grid.scale x))
    (hu : Γ ⊢[PRAAx] le one (scalarAt u x))
    (hqf : Γ ⊢[PRAAx] le one (scalarAt f.arithmetic.modulus x))
    (hqg : Γ ⊢[PRAAx] le one (scalarAt g.arithmetic.modulus x))
    (hCommon : Γ ⊢[PRAAx] common g x ≐ common f x)
    (hFact : Γ ⊢[PRAAx] fact (scalarAt g.arithmetic.horizon x) ≐ fact (scalarAt f.arithmetic.horizon x))
    (hRatio : Γ ⊢[PRAAx] le (succ (scalarAt g.arithmetic.modulus x)) (scalarAt grid.scale x))
    (hPlace : Γ ⊢[PRAAx] le (scalarAt c x*scalarAt f.arithmetic.modulus x)
      (scalarAt u x*pw (scalarAt grid.scale x) (num 12)))
    (fr : Γ ⊢[PRAAx] linearSourceRows f x (scalarAt cf x))
    (gr : Γ ⊢[PRAAx] linearSourceRows g x (scalarAt cg x))
    (rf : Γ ⊢[PRAAx] floorSourceReady f x) (rg : Γ ⊢[PRAAx] floorSourceReady g x)
    (mf : Γ ⊢[PRAAx] le (meshBudget grid x (scalarAt b x)) (scalarAt f.arithmetic.mesh x))
    (mg : Γ ⊢[PRAAx] le (meshBudget grid x (scalarAt b x)) (scalarAt g.arithmetic.mesh x))
    (dirF : Γ ⊢[PRAAx] le (positiveMoment f x) (negativeMoment f x+Bf))
    (dirG : Γ ⊢[PRAAx] le (negativeMoment g x) (positiveMoment g x+Bg)) :
    let w := withPhysicalWeights grid f g b u c
    let K := scalarAt w.order x
    let m := centralScale (scalarAt grid.denominator x) (scalarAt H x) K
    let a := scalarAt grid.scale x
    let C := num 17+scalarAt cf x+scalarAt cg x
    let i := selectedIndex grid H f g b u c cf cg x
    (Γ ⊢[PRAAx] le Bf (m*(sourceDenominator f x*one))) →
    (Γ ⊢[PRAAx] le Bg (m*(sourceDenominator g x*one))) →
    (Γ ⊢[PRAAx] lt (one+one+two*C*(num 18*tailCoefficient K)) a) →
    (Γ ⊢[PRAAx] lt i (scalarAt H x) ⋏ integerWindow f g x a (scalarAt b x) (scalarAt u x) (scalarAt c x) (rowCutoff grid i x)) := by
  intro w K m a C i payF payG threshold
  have ha₂ : Γ ⊢[PRAAx] le two a :=
    le_trans (le_of_eq_add (d := num 6) (by ipra_ring)) (le_trans (le_add_left (num 8) _) ha)
  have chosen := configured_physical_cutoff grid H f g b u c cf cg x Bf Bg one one
    hf hg hS hN ha₂ hu hqf hqg hCommon hFact hRatio hPlace fr gr dirF dirG payF payG threshold
  refine .andI chosen.andE₁ ?_
  exact selected_integer_remainders w H f g i x (scalarAt b x) (scalarAt u x) (scalarAt c x)
    hf hg rf rg hqf hqg mf mg ha chosen

theorem integer_window_of_paid_moments (grid : Grid) (H : PTm 1) (f g : Data)
    (b u c cf cg : PTm 1) (x Bf Bg : PTm n)
    (hf : Γ ⊢[PRAAx] matchingParameters (withPhysicalWeights grid f g b u c) H f x)
    (hg : Γ ⊢[PRAAx] matchingParameters (withPhysicalWeights grid f g b u c) H g x)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hN : Γ ⊢[PRAAx] le (scalarAt grid.denominator x+scalarAt grid.denominator x) (scalarAt H x))
    (ha : Γ ⊢[PRAAx] le (scalarAt b x+num 8) (scalarAt grid.scale x))
    (hu : Γ ⊢[PRAAx] le one (scalarAt u x))
    (hqf : Γ ⊢[PRAAx] le one (scalarAt f.arithmetic.modulus x))
    (hqg : Γ ⊢[PRAAx] le one (scalarAt g.arithmetic.modulus x))
    (hCommon : Γ ⊢[PRAAx] common g x ≐ common f x)
    (hFact : Γ ⊢[PRAAx] fact (scalarAt g.arithmetic.horizon x) ≐ fact (scalarAt f.arithmetic.horizon x))
    (hRatio : Γ ⊢[PRAAx] le (succ (scalarAt g.arithmetic.modulus x)) (scalarAt grid.scale x))
    (hPlace : Γ ⊢[PRAAx] le (scalarAt c x*scalarAt f.arithmetic.modulus x)
      (scalarAt u x*pw (scalarAt grid.scale x) (num 12)))
    (fr : Γ ⊢[PRAAx] linearSourceRows f x (scalarAt cf x))
    (gr : Γ ⊢[PRAAx] linearSourceRows g x (scalarAt cg x))
    (rf : Γ ⊢[PRAAx] floorSourceReady f x) (rg : Γ ⊢[PRAAx] floorSourceReady g x)
    (mf : Γ ⊢[PRAAx] le (meshBudget grid x (scalarAt b x)) (scalarAt f.arithmetic.mesh x))
    (mg : Γ ⊢[PRAAx] le (meshBudget grid x (scalarAt b x)) (scalarAt g.arithmetic.mesh x))
    (dirF : Γ ⊢[PRAAx] le (positiveMoment f x) (negativeMoment f x+Bf))
    (dirG : Γ ⊢[PRAAx] le (negativeMoment g x) (positiveMoment g x+Bg)) :
    let w := withPhysicalWeights grid f g b u c
    let K := scalarAt w.order x
    let m := centralScale (scalarAt grid.denominator x) (scalarAt H x) K
    let a := scalarAt grid.scale x
    let C := num 17+scalarAt cf x+scalarAt cg x
    let i := selectedIndex grid H f g b u c cf cg x
    (Γ ⊢[PRAAx] le Bf (m*(sourceDenominator f x*one))) →
    (Γ ⊢[PRAAx] le Bg (m*(sourceDenominator g x*one))) →
    (Γ ⊢[PRAAx] lt (one+one+two*C*(num 18*tailCoefficient K)) a) →
    (Γ ⊢[PRAAx] integerWindow f g x a (scalarAt b x) (scalarAt u x) (scalarAt c x) (rowCutoff grid i x)) := by
  intro w K m a C i payF payG threshold
  exact (indexed_integer_window_of_paid_moments grid H f g b u c cf cg x Bf Bg
    hf hg hS hN ha hu hqf hqg hCommon hFact hRatio hPlace fr gr rf rg mf mg dirF dirG payF payG threshold).andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeIntegerWindow
