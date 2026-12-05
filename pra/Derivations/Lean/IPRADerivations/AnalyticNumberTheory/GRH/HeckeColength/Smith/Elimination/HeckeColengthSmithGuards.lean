import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithNextMinimum

/-! The computed smaller matrix carries its canonical-input guard to
the next minimum, and a minimum at the cap forces all live digits to zero. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithGuards

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (power_positive remainder_small)
open HeckeColengthCappedValuation (capped_valuation_le)
open HeckeColengthNormalizedColumn (divisibleSourceColumn subst_divisibleSourceColumn
  divisibleResidueRow divisible_residue_row_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor subst_orderedResidueMinor)
open HeckeColengthSmithClearing (smithCrossClear subst_smithCrossClear)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells subst_smithMatrixCells smithMatrixMinimum
  smith_matrix_cells_index_at smith_matrix_minimum_position smith_matrix_minimum_divides_at)
open HeckeColengthSmithNextMinimum (reduced_matrix_cell smith_next_matrix_divisible_at)
open HeckeColengthSmithRemainder (divisible_row_congr)
open HeckeColengthSourceMinimum (minimumValuationPosition subst_minimumValuationPosition)

set_option autoImplicit false
set_option maxHeartbeats 820000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- A globally capped minimum can occur only when the original
canonical matrix is zero at every live residue coordinate. -/
theorem smith_matrix_zero_at_cap (p H A n d i j l : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d) (hn : Γ ⊢[PRAAx] le one n)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) (hl : Γ ⊢[PRAAx] lt l d)
    (reduced : Γ ⊢[PRAAx] divisibleSourceColumn (pw p H) d one (smithMatrixCells A n) (n*n))
    (cap : Γ ⊢[PRAAx] le H (smithMatrixMinimum p H d A n)) :
    Γ ⊢[PRAAx] entry (cell A i j) l ≐ zero := by
  let e := smithMatrixMinimum p H d A n
  let x := entry (cell A i j) l
  have location := smith_matrix_minimum_position p H d A n hd hn
  have upper : Γ ⊢[PRAAx] le e H :=
    le_congr location.andE₂.andE₂.andE₂.eqSymm (.eqRefl H) (capped_valuation_le p H _)
  have eq := le_antisymm upper cap
  have digit := divisible_residue_row_at (pw p H) d one (cell A i j) l
    (reduced_matrix_cell (pw p H) d A n i j hn hi hj reduced) hl
  have small := remainder_small (pw p H) x (power_positive p H hp) digit.andE₁
  exact small.eqSymm.eqTrans
    ((congrAp2 remF (.eqRefl x) (congrAp2 powF eq.eqSymm (.eqRefl p))).eqTrans
      (smith_matrix_minimum_divides_at p H d A n i j l hd hn hi hj hl))

/-- Any original live nonzero digit forces the actual bounded minimum
strictly below packet precision. -/
theorem smith_matrix_minimum_strict_at_nonzero (p H A n d i j l : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d) (hn : Γ ⊢[PRAAx] le one n)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) (hl : Γ ⊢[PRAAx] lt l d)
    (reduced : Γ ⊢[PRAAx] divisibleSourceColumn (pw p H) d one (smithMatrixCells A n) (n*n))
    (nonzero : Γ ⊢[PRAAx] neg (entry (cell A i j) l ≐ zero)) :
    Γ ⊢[PRAAx] lt (smithMatrixMinimum p H d A n) H := by
  refine .orE (lt_or_le (smithMatrixMinimum p H d A n) H) Prf.hyp0 ?_
  exact .botE _ (nonzero.wk.impE
    (smith_matrix_zero_at_cap p H A n d i j l hp.wk hd.wk hn.wk hi.wk hj.wk hl.wk reduced.wk Prf.hyp0))

private theorem divisible_row_one (Q d b X : PTm k)
    (h : Γ ⊢[PRAAx] divisibleResidueRow Q d b X) :
    Γ ⊢[PRAAx] divisibleResidueRow Q d one X := by
  ipra_enter [hl] with [h]
  exact .andI (divisible_residue_row_at _ _ _ _ _ h hl).andE₁ (rem_one _)

/-- The next packed matrix already satisfies the full canonical digit
guard of the next invocation of the same Smith step. -/
theorem smith_next_matrix_reduced (P C p H A m : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one (width P))
    (precision : Γ ⊢[PRAAx] modulus P ≐ pw p H) :
    let n := succ m
    let Q := modulus P
    let d := width P
    let Z := smithMatrixCells A n
    let s := minimumValuationPosition p H d Z (n*n)
    let a := quo s d
    let r := quo a n
    let c := rem a n
    let B := smithCrossClear P C A r c n
    let R := orderedResidueMinor B m r c
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d one Z (n*n)) →
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d one (smithMatrixCells R m) (m*m)) := by
  intro n Q d Z s a r c B R reduced
  ipra_enter [live] with [hp, hd, precision, reduced] using [n, Q, d, Z, s, a, r, c, B, R, modulus, width]
  have hm := (zero_or_succ (Syn.shift m)).orE
    (.botE _ (lt_irrefl (var 0) _ (lt_of_lt_of_le
      (lt_congr (.eqRefl _) ((congrMul Prf.hyp0 Prf.hyp0).eqTrans (mul_zero zero)) live.wk)
      (zero_le (var 0)))))
    (le_congr (.eqRefl one) Prf.hyp0.eqSymm (Order.succ_le_succ (zero_le _)))
  exact divisible_row_one _ _ _ _ (divisible_row_congr _ _ _ (smith_matrix_cells_index_at _ _ _ live).eqSymm
    (smith_next_matrix_divisible_at _ _ _ _ _ _ (quo (var 0) (Syn.shift m)) (rem (var 0) (Syn.shift m))
      hp hd precision (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hm) live) (rem_lt _ _ hm) reduced))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithGuards
