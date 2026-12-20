import IPRADerivations.Analysis.Euler.Integration.GaussianMellinCellNorm
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianWeightedNormRoots

/-! A precision bound for the Mellin power makes the error in the
squared modulus at most `1/H²`. The lower square-root sample plus
`2/H` then bounds the product. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianMellinCellMajorant

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (powerData powerF)
open GaussianEuclideanDistanceName (fraction)
open GaussianExponentialRealPart (squarePrecision)
open GaussianMellinPowerNorm (halfReal)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalSumMajorant (majorized)
open GaussianRationalSyntheticBounds (add_monotone)
open GaussianWeightedNormRoots (lower majorized_of_squared_bound)
open RationalArithmetic (add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem original_cell_majorized (v p z B a b A D H : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z B a b)
    (half : Γ ⊢[PRAAx] halfReal z B)
    (hD : Γ ⊢[PRAAx] le one D) (cap : Γ ⊢[PRAAx] bounded v A D)
    (hH : Γ ⊢[PRAAx] le one H)
    (paid : Γ ⊢[PRAAx] le (two*(A*A)*(H*H)) ((D*D)*unit p)) :
    let x := powerData z B a b
    let u := ap2 powerF (squarePrecision powerF p x) x
    Γ ⊢[PRAAx] majorized (qmul u v) (add (lower v b a H) (fraction two H)) := by
  intro x u
  have errorDen := positive_product _ _ (positive_product D D hD hD) (unit_positive p)
  have hHH := positive_product H H hH hH
  have error := GaussianEuclideanDistanceName.fraction_order _ _ _ _ errorDen hHH
    (le_congr (mul_comm _ _) (one_mul _).eqSymm paid)
  have old := GaussianMellinCellNorm.original_cell_squared_bound v p z B a b A D hs half hD cap
  exact majorized_of_squared_bound (qmul u v) v a b H hs.andE₂.andE₁ hH
    (RationalArgmin.transitive old (add_monotone _ _ _ _ (RationalArgmin.reflexive _) error))

#print axioms original_cell_majorized

end LeanProofs.IPRA.Analysis.GaussianMellinCellMajorant
