import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPairedIntegerWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderOneSidedTransfer

/-! Apply the terminal volume comparison at the ordinary cutoff
computed by the paired integer window. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPairedNearBound

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeIntegerWindow (selectedIndex)
open PrimeRemainderCenterName (source)
open PrimeRemainderHarmonicBound (SmoothingData remainderDen remainderNeg remainderPos)
open PrimeRemainderOneSidedTransfer (near_remainder_of_terminal_volumes)
open PrimeRemainderPairScale (pairScaleFloor)
open PrimeRemainderPairedIntegerWindow (paired_integer_window)
open PrimeRemainderPairedSourceConfiguration (Inputs commonGrid originalSource scan)
open PrimeRemainderUniformCenterCap (cap)
open PrimeRemainderWindowIntegerSmoothing (atCutoff)
open PrimeRemainderWindowRowCutoff (rowCutoff)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalSignedComparison (lowerVolume upperVolume)

variable {Γ : List (Fm PTm 1)}

def selectedCutoff (s : Inputs) (u c : PTm 1) : PTm 1 :=
  let x : PTm 1 := var 0
  let f := originalSource s s.leftModulus
  let g := originalSource s s.rightModulus
  let cf := cap s.leftModulus s.twist s.length
  let cg := cap s.rightModulus s.twist s.length
  rowCutoff (commonGrid s) (selectedIndex (commonGrid s) (scan s) f g s.exponent u c cf cg x) x

/-- The near cutoff uses the original left modulus, center, mesh and
factorial from the same paired construction. -/
def nearSource (s : Inputs) (N : PTm 1) : SmoothingData :=
  { (originalSource s s.leftModulus).arithmetic with cutoff := N }

private theorem scalar_variable (f : PTm 1) :
    scalarAt f (var 0) = f := by
  have η : (fun _ : Fin 1 => (var 0 : PTm 1)) = var := by
    funext i
    fin_cases i
    rfl
  simp only [scalarAt, η, Syn.subst_id]

/-- The original terminal rank and rounded volumes must be supplied
for these exact near and far cutoffs and their shared center data. -/
def terminalComparisons (s : Inputs) (u c n m logB logDen r dim level height vp vm gp gm eu el : PTm 1) :
    Fm PTm 1 :=
  let x : PTm 1 := var 0
  let N := selectedCutoff s u c
  let f := originalSource s s.leftModulus
  let g := originalSource s s.rightModulus
  let near := nearSource s n
  let cp := scalarAt f.centerPos x
  let cn := scalarAt f.centerNeg x
  let y := pairT N x
  let df := atCutoff f.arithmetic
  let dg := atCutoff g.arithmetic
  let F := remainderDen df y
  let G := remainderDen dg y
  let P := remainderPos df y (scalarAt f.centerNeg x)
  let M := remainderNeg df y (scalarAt f.centerPos x)
  let R := remainderPos dg y (scalarAt g.centerNeg x)
  let S := remainderNeg dg y (scalarAt g.centerPos x)
  let D := remainderDen near x
  let J := u*(m*pw logDen (num 4))
  let t := J*(u*F*G*remainderPos near x cn+D*(u*G*M+c*F*R))
  let w := J*(u*F*G*remainderNeg near x cp+D*(u*G*P+c*F*S))
  let loss := (phi (scalarAt near.modulus x)*c*pw logB (num 4))*(D*u*F*G)
  le ((two*(N*N)*level)*dim) ((two*(N*N)*level+one)*r) ⋏
    le (num 10*(eu+el)) (r*loss) ⋏ upperVolume r height loss t w vp vm gp gm eu ⋏
    lowerVolume r dim height loss vp vm gp gm el

/-- Apply the explicit terminal comparison at the actual selected
far integer and retain its separate physical window error. -/
theorem paired_near_bound (s : Inputs) (u c n m logB logDen r dim level height vp vm gp gm eu el : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (scale : Γ ⊢[PRAAx] le
      (PrimeRemainderPairScale.pairScaleFloor s.leftModulus s.rightModulus s.twist s.length s.exponent)
      s.geometry.scale)
    (hu : Γ ⊢[PRAAx] le one u)
    (place : Γ ⊢[PRAAx] le (c*s.leftModulus) (u*pw s.geometry.scale (num 12)))
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r dim)
    (hLevel : Γ ⊢[PRAAx] le (num 5) level)
    (terminal : Γ ⊢[PRAAx] terminalComparisons s u c n m logB logDen r dim level height vp vm gp gm eu el) :
    let x : PTm 1 := var 0
    let f := originalSource s s.leftModulus
    let near := nearSource s n
    let cp := scalarAt f.centerPos x
    let cn := scalarAt f.centerNeg x
    let B := pw s.geometry.scale s.exponent
    let D := remainderDen near x
    let J := m*pw logDen (num 4)
    let H := num 11*phi (scalarAt near.modulus x)*c*pw logB (num 4)
    Γ ⊢[PRAAx] le (B*J*u*remainderPos near x cn)
      (B*J*u*remainderNeg near x cp+D*(B*H+J*(num 3*u+two*c))) := by
  intro x f near cp cn B D J H
  let N := selectedCutoff s u c
  let g := originalSource s s.rightModulus
  have window := paired_integer_window s u c srcF srcG scale hu place
  have positive : Γ ⊢[PRAAx] le one N :=
    le_trans (pw_one_le Common.one_le_two _) window.andE₁.andE₁
  have qf : Γ ⊢[PRAAx] le one (scalarAt f.arithmetic.modulus x) := by
    simp only [x, scalar_variable]
    exact srcF.andE₁
  have qg : Γ ⊢[PRAAx] le one (scalarAt g.arithmetic.modulus x) := by
    simp only [x, scalar_variable]
    exact srcG.andE₁
  exact near_remainder_of_terminal_volumes near f g x N cp cn u c B m logB logDen r dim
    level height vp vm gp gm eu el positive hu qf qg hr hrv hLevel terminal.andE₁ window.andE₂ terminal.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPairedNearBound
