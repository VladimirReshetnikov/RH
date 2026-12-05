import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimePhysicalWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeWindowWeights

/-! Use the configured original physical window to select the cutoff
at the prescribed physical tolerance. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeWindowSelector

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeModel (sourceDenominator)
open CenteredGeometricPrimeMoment (Data common negativeMoment positiveMoment)
open CenteredGeometricPrimePhysicalWindow (favorable_physical_cutoff linearSourceRows physicalGrid withPhysicalGrowth)
open CenteredGeometricPrimeSource (sourceNeg sourcePos)
open CenteredGeometricPrimeWindow (matchingParameters)
open CenteredGeometricPrimeWindowWeights (physical_tolerance_of_selected_row physical_weight_guards
  physical_weight_parameters physical_weight_tolerance source_scale_le_of_modulus withPhysicalWeights)
open SignedGammaGeometricMoments (tailCoefficient)
open SignedGammaGeometricWeights (centralScale)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The configured exact window selects a bounded original row for
the normalized mixture at precision 1/a^b. -/
theorem configured_physical_cutoff (grid : Grid) (horizon : PTm 1) (f g : Data)
    (b u c cf cg : PTm 1) (x Bf Bg Gf Gg : PTm n)
    (hf : Γ ⊢[PRAAx] matchingParameters (withPhysicalWeights grid f g b u c) horizon f x)
    (hg : Γ ⊢[PRAAx] matchingParameters (withPhysicalWeights grid f g b u c) horizon g x)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hN : Γ ⊢[PRAAx] le (scalarAt grid.denominator x+scalarAt grid.denominator x) (scalarAt horizon x))
    (ha : Γ ⊢[PRAAx] le two (scalarAt grid.scale x))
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
    (dirF : Γ ⊢[PRAAx] le (positiveMoment f x) (negativeMoment f x+Bf))
    (dirG : Γ ⊢[PRAAx] le (negativeMoment g x) (positiveMoment g x+Bg)) :
    let w := withPhysicalWeights grid f g b u c
    let geo := physicalGrid (withPhysicalGrowth w f g cf cg) horizon f g
    let N := scalarAt horizon x
    let a := scalarAt grid.scale x
    let S := scalarAt grid.denominator x
    let K := scalarAt w.order x
    let Zf := sourceDenominator f x
    let Zg := sourceDenominator g x
    let m := centralScale S N K
    let C := num 17+scalarAt cf x+scalarAt cg x
    let d := scalarAt b x
    let U := scalarAt u x
    let V := scalarAt c x
    let j := geo.favorableIndex N x
    let t := pw a (num 3)*j
    (Γ ⊢[PRAAx] le Bf (m*(Zf*Gf))) →
    (Γ ⊢[PRAAx] le Bg (m*(Zg*Gg))) →
    (Γ ⊢[PRAAx] lt (Gf+Gg+two*C*(num 18*tailCoefficient K)) a) →
    (Γ ⊢[PRAAx] lt j N ⋏ (le one S ⋏ ((le (pw a (num 2)*S) t ⋏ le t (pw a (num 4)*S)) ⋏
      le (pw a d*(U*Zg*inst2 (sourcePos f) j x+V*Zf*inst2 (sourceNeg g) j x))
        (pw a d*(U*Zg*inst2 (sourceNeg f) j x+V*Zf*inst2 (sourcePos g) j x)+U*Zg*Zf)))) := by
  intro w geo N a S K Zf Zg m C d U V j t payF payG threshold
  have ha' : Γ ⊢[PRAAx] le one a := le_trans (le_succ_self one) ha
  have guards := physical_weight_guards grid f g b u c x ha' hu hqf hqg hCommon hFact hPlace
  have tolerance := physical_weight_tolerance (Γ := Γ) grid f g b u c x
  have found := favorable_physical_cutoff w horizon f g cf cg x (succ d) Bf Bg Gf Gg
    hf hg hS hN ha guards.andE₁ guards.andE₂.andE₁ guards.andE₂.andE₂ hqf hqg fr gr dirF dirG
    tolerance payF payG threshold
  have columns := physical_weight_parameters grid f g b u c x
  let p := inst2 (sourcePos f) j x
  let k := inst2 (sourceNeg f) j x
  let v := inst2 (sourcePos g) j x
  let m := inst2 (sourceNeg g) j x
  have row := found.andE₂.andE₂.andE₂
  change Γ ⊢[PRAAx] le (scalarAt w.multiplier x*(S*p)+scalarAt w.place x*(S*m))
    (scalarAt w.multiplier x*(S*k)+scalarAt w.place x*(S*v)+scalarAt w.tolerance x) at row
  rw [columns.2.1, columns.2.2.1, columns.2.2.2] at row
  have cap := source_scale_le_of_modulus f g x a hqf hqg hCommon hFact hRatio
  have close := physical_tolerance_of_selected_row p k v m S a d U V Zf Zg hS ha' cap row
  exact .andI found.andE₁ (.andI found.andE₂.andE₁ (.andI found.andE₂.andE₂.andE₁ close))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeWindowSelector
