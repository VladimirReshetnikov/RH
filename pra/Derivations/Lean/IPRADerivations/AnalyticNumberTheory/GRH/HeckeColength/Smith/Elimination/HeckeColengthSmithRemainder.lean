import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithClearing
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryDivisibility
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueOrderedMinor

/-! Transport a common residue divisor through the two sides of the
computed Smith shear and the original ordered deletion. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithRemainder

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot slot_bound)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryDivisibility (product_rem_zero_of_divisible)
open HeckeColengthNormalizedColumn (divisibleResidueRow subst_divisibleResidueRow divisible_residue_row_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (negativeWord)
open HeckeColengthPivotQuotient (findQuotient)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open HeckeColengthResidueAdd (sum_vector_at)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor ordered_residue_minor_cell_at)
open HeckeColengthSmithClearing (smithRowClear subst_smithRowClear smith_row_clear_pivot_at
  smith_row_clear_nonpivot_at smithTranspose smith_transpose_at smithCrossClear)

set_option autoImplicit false
set_option maxHeartbeats 730000

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem divisible_row_congr {A B : PTm k} (Q d b : PTm k)
    (eq : Γ ⊢[PRAAx] A ≐ B) (h : Γ ⊢[PRAAx] divisibleResidueRow Q d b A) :
    Γ ⊢[PRAAx] divisibleResidueRow Q d b B := by
  ipra_enter [hl] with [eq, h]
  have digit := divisible_residue_row_at _ _ _ _ _ h hl
  have equal := entry_congr eq (.eqRefl (var 0))
  exact .andI (lt_congr equal (.eqRefl _) digit.andE₁)
    ((congrAp2 remF equal.eqSymm (.eqRefl _)).eqTrans digit.andE₂)

private theorem smith_row_clear_divisible_coordinate (P C A r c n i j l b t : PTm k)
    (hQ : Γ ⊢[PRAAx] le one (modulus P)) (hb : Γ ⊢[PRAAx] le one b)
    (precision : Γ ⊢[PRAAx] modulus P ≐ b*t)
    (hr : Γ ⊢[PRAAx] lt r n) (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n)
    (hl : Γ ⊢[PRAAx] lt l (width P))
    (row : Γ ⊢[PRAAx] divisibleResidueRow (modulus P) (width P) b (cell A i j))
    (pivot : Γ ⊢[PRAAx] divisibleResidueRow (modulus P) (width P) b (cell A r j)) :
    let x := entry (cell (smithRowClear P C A r c n) i j) l
    Γ ⊢[PRAAx] lt x (modulus P) ⋏ rem x b ≐ zero := by
  intro x
  let Q := modulus P
  let d := width P
  let T := productTable P C
  let K := negativeWord P (findQuotient P C (cell A r c) (cell A i c))
  let X := cell A i j
  let Y := cell A r j
  let V := productVector Q T d K Y
  have target := divisible_residue_row_at Q d b X l row hl
  refine .orE (eq_or_ne i r) ?_ ?_
  · have same : (i ≐ r) :: Γ ⊢[PRAAx] cell (smithRowClear P C A r c n) i j ≐ cell A i j :=
      (entry_congr (entry_congr (.eqRefl _) Prf.hyp0) (.eqRefl j)).eqTrans
        ((smith_row_clear_pivot_at P C A r c n j hr hj).wk.eqTrans
          (entry_congr (entry_congr (.eqRefl A) Prf.hyp0.eqSymm) (.eqRefl j)))
    have digit := entry_congr same (.eqRefl l)
    exact .andI (lt_congr digit.eqSymm (.eqRefl Q) target.andE₁.wk)
      ((congrAp2 remF digit (.eqRefl b)).eqTrans target.andE₂.wk)
  · have same := smith_row_clear_nonpivot_at P C A r c n i j hr.wk hi.wk hj.wk Prf.hyp0
    have digit := (entry_congr same (.eqRefl l)).eqTrans (sum_vector_at Q d X V l hl).wk
    have reduced := lt_congr digit.eqSymm (.eqRefl Q) (rem_lt _ _ hQ).wk
    have product := product_rem_zero_of_divisible Q d b t T K Y l hQ hb precision hl pivot
    have sum := rem_add_congr (Common.pos_of_one_le hb)
      (target.andE₂.eqTrans (rem_zero b).eqSymm) (product.eqTrans (rem_zero b).eqSymm)
    have zeroed := sum.eqTrans ((congrAp2 remF (add_zero zero) (.eqRefl b)).eqTrans (rem_zero b))
    have reduce := rem_of_multiple_precision Q b t (entry X l + entry V l) hQ hb precision
    exact .andI reduced ((congrAp2 remF digit (.eqRefl b)).eqTrans (reduce.eqTrans zeroed).wk)

/-- The literal row shear preserves both reduction and any common
divisor covered by the same packet precision. -/
theorem smith_row_clear_divisible (P C A r c n i j b t : PTm k)
    (hQ : Γ ⊢[PRAAx] le one (modulus P)) (hb : Γ ⊢[PRAAx] le one b)
    (precision : Γ ⊢[PRAAx] modulus P ≐ b*t)
    (hr : Γ ⊢[PRAAx] lt r n) (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n)
    (row : Γ ⊢[PRAAx] divisibleResidueRow (modulus P) (width P) b (cell A i j))
    (pivot : Γ ⊢[PRAAx] divisibleResidueRow (modulus P) (width P) b (cell A r j)) :
    Γ ⊢[PRAAx] divisibleResidueRow (modulus P) (width P) b (cell (smithRowClear P C A r c n) i j) := by
  ipra_enter [hl] with [hQ, hb, precision, hr, hi, hj, row, pivot] using [modulus, width]
  exact smith_row_clear_divisible_coordinate _ _ _ _ _ _ _ _ _ _ _ hQ hb precision hr hi hj hl row pivot

/-- The two-sided shear preserves the common divisor in a cell using
only its original two-by-two pivot cross. -/
theorem smith_cross_clear_divisible (P C A r c n i j b t : PTm k)
    (hQ : Γ ⊢[PRAAx] le one (modulus P)) (hb : Γ ⊢[PRAAx] le one b)
    (precision : Γ ⊢[PRAAx] modulus P ≐ b*t)
    (hr : Γ ⊢[PRAAx] lt r n) (hc : Γ ⊢[PRAAx] lt c n)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n)
    (target : Γ ⊢[PRAAx] divisibleResidueRow (modulus P) (width P) b (cell A i j))
    (row : Γ ⊢[PRAAx] divisibleResidueRow (modulus P) (width P) b (cell A r j))
    (col : Γ ⊢[PRAAx] divisibleResidueRow (modulus P) (width P) b (cell A i c))
    (pivot : Γ ⊢[PRAAx] divisibleResidueRow (modulus P) (width P) b (cell A r c)) :
    Γ ⊢[PRAAx] divisibleResidueRow (modulus P) (width P) b (cell (smithCrossClear P C A r c n) i j) := by
  let B := smithRowClear P C A r c n
  let BT := smithTranspose B n
  let R := smithRowClear P C BT c r n
  let Q := modulus P
  let d := width P
  have target' := smith_row_clear_divisible P C A r c n i j b t hQ hb precision hr hi hj target row
  have col' := smith_row_clear_divisible P C A r c n i c b t hQ hb precision hr hi hc col pivot
  have targetT := divisible_row_congr Q d b (smith_transpose_at B n j i hj hi).eqSymm target'
  have pivotT := divisible_row_congr Q d b (smith_transpose_at B n c i hc hi).eqSymm col'
  have result := smith_row_clear_divisible P C BT c r n j i b t hQ hb precision hc hj hi targetT pivotT
  exact divisible_row_congr Q d b (smith_transpose_at R n i j hi hj).eqSymm result

/-- The actual smaller matrix after ordered deletion retains the common
divisor at the same four live original cells. -/
theorem smith_ordered_remainder_divisible (P C A r c m i j b t : PTm k)
    (hQ : Γ ⊢[PRAAx] le one (modulus P)) (hb : Γ ⊢[PRAAx] le one b)
    (precision : Γ ⊢[PRAAx] modulus P ≐ b*t)
    (hr : Γ ⊢[PRAAx] lt r (succ m)) (hc : Γ ⊢[PRAAx] lt c (succ m))
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    let a := slot r i
    let e := slot c j
    let Q := modulus P
    let d := width P
    let B := smithCrossClear P C A r c (succ m)
    (Γ ⊢[PRAAx] divisibleResidueRow Q d b (cell A a e)) →
    (Γ ⊢[PRAAx] divisibleResidueRow Q d b (cell A r e)) →
    (Γ ⊢[PRAAx] divisibleResidueRow Q d b (cell A a c)) →
    (Γ ⊢[PRAAx] divisibleResidueRow Q d b (cell A r c)) →
    (Γ ⊢[PRAAx] divisibleResidueRow Q d b (cell (orderedResidueMinor B m r c) i j)) := by
  intro a e Q d B target row col pivot
  have stays := smith_cross_clear_divisible P C A r c (succ m) a e b t hQ hb precision hr hc
    (slot_bound m r i hi) (slot_bound m c j hj) target row col pivot
  exact divisible_row_congr Q d b (ordered_residue_minor_cell_at B m r c i j hi hj).eqSymm stays

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithRemainder
