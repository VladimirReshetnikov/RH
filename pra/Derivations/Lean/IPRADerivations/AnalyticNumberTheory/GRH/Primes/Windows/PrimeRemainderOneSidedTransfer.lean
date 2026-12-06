import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowSignedTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalSignedComparison

/-! Combine the signed bound at the selected integer cutoff with the
same-cutoff determinant comparison in the one-sided argument. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderOneSidedTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeModelGuard (totient_positive)
open CenteredGeometricPrimeMoment (Data)
open GammaEulerMesh (factorial_positive)
open GaussianRationalHorner (positive_product)
open PrimeRemainderHarmonicBound (SmoothingData logNum remainderDen remainderNeg remainderPos)
open PrimeRemainderWindowIntegerSmoothing (atCutoff at_cutoff_field at_cutoff_value)
open PrimeRemainderWindowPointwiseGrowth (harmonic_log_at_row_power)
open PrimeRemainderWindowRowCutoff (rowCutoff)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalSignedComparison (lowerVolume main_inequality_from_original_rank upperVolume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Positivity uses the literal cutoff and the original modulus, with
no additional bound on the mesh or on the stored center. -/
theorem ordinary_cutoff_denominator_positive (data : SmoothingData) (N x : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hq : Γ ⊢[PRAAx] le one (scalarAt data.modulus x)) :
    Γ ⊢[PRAAx] le one (remainderDen (atCutoff data) (pairT N x)) := by
  let d := atCutoff data
  let y := pairT N x
  have hc := le_congr (.eqRefl one) (at_cutoff_value data N x).eqSymm hN
  have hm := le_congr (.eqRefl one) (at_cutoff_field data.modulus N x).eqSymm hq
  exact positive_product _ _ (positive_product _ _
    (positive_product _ _ (totient_positive (scalarAt d.modulus y) hm) hc) (factorial_positive _))
    (factorial_positive _)

/-- The upper power endpoint supplies a polynomial bound for the
ordinary finite harmonic logarithm on the original factorial. -/
theorem selected_cutoff_log_upper (grid : Grid) (i x M L : PTm n)
    (hN : Γ ⊢[PRAAx] le one (rowCutoff grid i x))
    (hUpper : Γ ⊢[PRAAx] le (rowCutoff grid i x) (pw (num 9) (pw (scalarAt grid.scale x) (num 4)))) :
    Γ ⊢[PRAAx] le (logNum M (fact L) (rowCutoff grid i x))
      (num 4*pw (scalarAt grid.scale x) (num 4)*fact L) :=
  harmonic_log_at_row_power M (fact L) (rowCutoff grid i x) (pw (scalarAt grid.scale x) (num 4)) hN hUpper

/-- This is the signed far cancellation in the one-sided argument.
Here the determinant estimate bounds the near remainder minus the
chosen far mixture by `H/J`, on the original ordinary programs. -/
theorem near_remainder_of_selected_far (near : SmoothingData) (f g : Data)
    (x N cp cn U V B H J : PTm n)
    (hN : Γ ⊢[PRAAx] le one N)
    (hqf : Γ ⊢[PRAAx] le one (scalarAt f.arithmetic.modulus x))
    (hqg : Γ ⊢[PRAAx] le one (scalarAt g.arithmetic.modulus x))
    (far :
      let y := pairT N x
      let df := atCutoff f.arithmetic
      let dg := atCutoff g.arithmetic
      let F := remainderDen df y
      let G := remainderDen dg y
      let P := remainderPos df y (scalarAt f.centerNeg x)
      let M := remainderNeg df y (scalarAt f.centerPos x)
      let R := remainderPos dg y (scalarAt g.centerNeg x)
      let S := remainderNeg dg y (scalarAt g.centerPos x)
      Γ ⊢[PRAAx] le (B*(U*G*P+V*F*S)) (B*(U*G*M+V*F*R)+(num 3*U+two*V)*F*G))
    (determinant :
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
      let A := remainderPos near x cn
      let C := remainderNeg near x cp
      Γ ⊢[PRAAx] le (J*(U*F*G*A+D*(U*G*M+V*F*R)))
        (J*(U*F*G*C+D*(U*G*P+V*F*S))+H*(D*U*F*G))) :
    let D := remainderDen near x
    let A := remainderPos near x cn
    let C := remainderNeg near x cp
    Γ ⊢[PRAAx] le (B*J*U*A)
      (B*J*U*C+D*(B*H*U+J*(num 3*U+two*V))) := by
  intro D A C
  let y := pairT N x
  let df := atCutoff f.arithmetic
  let dg := atCutoff g.arithmetic
  let F := remainderDen df y
  let G := remainderDen dg y
  let P := remainderPos df y (scalarAt f.centerNeg x)
  let M := remainderNeg df y (scalarAt f.centerPos x)
  let R := remainderPos dg y (scalarAt g.centerNeg x)
  let S := remainderNeg dg y (scalarAt g.centerPos x)
  let T := B*J*D*((U*G*M+V*F*R)+(U*G*P+V*F*S))
  have both := add_le_add₂ (mul_le_mul_left B determinant) (mul_le_mul_left (J*D) far)
  have cleared : Γ ⊢[PRAAx] le ((F*G)*(B*J*U*A)+T)
      ((F*G)*(B*J*U*C+D*(B*H*U+J*(num 3*U+two*V)))+T) :=
    le_congr (by unfold T; ipra_ring) (by unfold T; ipra_ring) both
  have hF := ordinary_cutoff_denominator_positive f.arithmetic N x hN hqf
  have hG := ordinary_cutoff_denominator_positive g.arithmetic N x hN hqg
  exact Common.mul_cancel_le (positive_product _ _ hF hG) (le_of_add_le_add_right cleared)

/-- Pay the original near remainder using the terminal rank and the two
rounded volume comparisons on the same ordinary cutoffs. -/
theorem near_remainder_of_terminal_volumes (near : SmoothingData) (f g : Data)
    (x N cp cn U V B m logB logDen r dim level height vp vm gp gm eu el : PTm n)
    (hN : Γ ⊢[PRAAx] le one N)
    (hU : Γ ⊢[PRAAx] le one U)
    (hqf : Γ ⊢[PRAAx] le one (scalarAt f.arithmetic.modulus x))
    (hqg : Γ ⊢[PRAAx] le one (scalarAt g.arithmetic.modulus x))
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r dim)
    (hLevel : Γ ⊢[PRAAx] le (num 5) level)
    (rank : Γ ⊢[PRAAx] le ((two*(N*N)*level)*dim) ((two*(N*N)*level+one)*r))
    (far :
      let y := pairT N x
      let df := atCutoff f.arithmetic
      let dg := atCutoff g.arithmetic
      let F := remainderDen df y
      let G := remainderDen dg y
      let P := remainderPos df y (scalarAt f.centerNeg x)
      let M := remainderNeg df y (scalarAt f.centerPos x)
      let R := remainderPos dg y (scalarAt g.centerNeg x)
      let S := remainderNeg dg y (scalarAt g.centerPos x)
      Γ ⊢[PRAAx] le (B*(U*G*P+V*F*S)) (B*(U*G*M+V*F*R)+(num 3*U+two*V)*F*G))
    (volumes :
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
      let J := U*(m*pw logDen (num 4))
      let t := J*(U*F*G*remainderPos near x cn+D*(U*G*M+V*F*R))
      let s := J*(U*F*G*remainderNeg near x cp+D*(U*G*P+V*F*S))
      let loss := (phi (scalarAt near.modulus x)*V*pw logB (num 4))*(D*U*F*G)
      Γ ⊢[PRAAx] le (num 10*(eu+el)) (r*loss) ⋏
        upperVolume r height loss t s vp vm gp gm eu ⋏ lowerVolume r dim height loss vp vm gp gm el) :
    let D := remainderDen near x
    let A := remainderPos near x cn
    let C := remainderNeg near x cp
    let J := m*pw logDen (num 4)
    let H := num 11*phi (scalarAt near.modulus x)*V*pw logB (num 4)
    Γ ⊢[PRAAx] le (B*J*U*A)
      (B*J*U*C+D*(B*H+J*(num 3*U+two*V))) := by
  intro D A C J H
  have comparison := main_inequality_from_original_rank hr hrv hN hLevel rank
    volumes.andE₁ volumes.andE₂.andE₁ volumes.andE₂.andE₂
  have nearBound := near_remainder_of_selected_far near f g x N cp cn U V B H (U*J) hN hqf hqg far
    (le_congr (.eqRefl _) (by unfold H J; ipra_ring) comparison)
  exact Common.mul_cancel_le hU (le_congr (by ipra_ring) (by ipra_ring) nearBound)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderOneSidedTransfer
