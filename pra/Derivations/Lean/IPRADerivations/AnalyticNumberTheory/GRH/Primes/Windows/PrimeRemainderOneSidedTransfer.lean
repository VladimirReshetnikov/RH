import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowSignedTransfer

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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderOneSidedTransfer
