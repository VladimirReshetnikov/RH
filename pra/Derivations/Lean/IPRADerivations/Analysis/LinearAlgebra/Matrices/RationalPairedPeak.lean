import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnPeak
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct
import IPRADerivations.Foundations.BackwardViability

/-! # Complex samples at a maximal real coordinate

Two consecutive rows hold the real and imaginary coordinates of
one sample. The sample containing a maximal coordinate has at least
half the squared modulus of any sample in the column. -/

set_option autoImplicit false
set_option maxHeartbeats 1720000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open LeanProofs.IPRA.Foundations.BackwardViability (bit_of_lt_two)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMetric (qnormSq)
open RationalAlgebra (add_commutative add_congr multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (add multiply)
open RationalDivision (rationalEq_of_eq rationalEq_refl)
open RationalKroneckerProduct (kron_lt_mul kron_quo_lt)
open RationalMatrixAlgebra (cell_congr)
open RationalOrderLaws (sq_nonneg rationalLE_of_add_nonneg rationalLE_add_nonneg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i m T : PTm n}

def pairedValue (Y i j : PTm n) :=
  pairT (cell Y (two*i+zero) j) (cell Y (two*i+one) j)

def pairedPeak (Y m j : PTm n) := quo (peak Y (m*two) j) two

ipra_subst pairedValue [subst_pairT,subst_cell,PTm.subst_add,PTm.subst_mul,InductTactics.subst_two]
ipra_subst pairedPeak [quo,subst_ap2,subst_peak,PTm.subst_mul,InductTactics.subst_two]

theorem paired_norm (Y i j : PTm n) :
    Γ ⊢[PRAAx] qnormSq (pairedValue Y i j) ≐
      add (multiply (cell Y (two*i+zero) j) (cell Y (two*i+zero) j))
        (multiply (cell Y (two*i+one) j) (cell Y (two*i+one) j)) :=
  add_congr (multiply_congr (fst_pair _ _) (fst_pair _ _))
    (multiply_congr (snd_pair _ _) (snd_pair _ _))

theorem coordinate_le_paired (Y p j : PTm n) :
    Γ ⊢[PRAAx] rationalLE (multiply (cell Y p j) (cell Y p j))
      (qnormSq (pairedValue Y (quo p two) j)) := by
  have qr := div_mod (Γ := Γ) p one
  have row := qr.andE₁
  ipra_rcases bit_of_lt_two qr.andE₂ as z | o with [row]
  · have e := cell_congr (.eqRefl Y) (row.eqTrans (congrAdd (.eqRefl _) z)) (.eqRefl j)
    refine rationalLE_congr (multiply_congr e e).eqSymm (paired_norm Y (quo p two) j).eqSymm ?_
    exact rationalLE_of_add_nonneg (sq_nonneg _) (rationalEq_refl _)
  · have e := cell_congr (.eqRefl Y) (row.eqTrans (congrAdd (.eqRefl _) o)) (.eqRefl j)
    refine rationalLE_congr (multiply_congr e e).eqSymm (paired_norm Y (quo p two) j).eqSymm ?_
    exact rationalLE_of_add_nonneg (sq_nonneg _) (rationalEq_of_eq (add_commutative _ _))

theorem paired_peak_lt (Y j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] lt (pairedPeak Y m j) m :=
  kron_quo_lt (peak_lt Y j (kron_lt_mul (i₂ := zero) hi Common.one_le_two))

theorem paired_upper (Y j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    let p := peak Y (m*two) j
    let t := multiply (cell Y p j) (cell Y p j)
    Γ ⊢[PRAAx] rationalLE (qnormSq (pairedValue Y i j)) (add t t) := by
  intro p t
  have re := maximal Y j (kron_lt_mul (i₂ := zero) hi Common.one_le_two)
  have im := maximal Y j (kron_lt_mul (i₂ := one) hi (le_refl two))
  exact rationalLE_congr (paired_norm Y i j).eqSymm (.eqRefl _) (rationalLE_add_nonneg re im)

theorem paired_peak_bound (Y j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    let u := qnormSq (pairedValue Y (pairedPeak Y m j) j)
    Γ ⊢[PRAAx] rationalLE (qnormSq (pairedValue Y i j)) (add u u) := by
  intro u
  have h := coordinate_le_paired (Γ := Γ) Y (peak Y (m*two) j) j
  exact transitive (paired_upper Y j hi) (rationalLE_add_nonneg h h)

theorem paired_peak_above {Y j : PTm n} (hi : Γ ⊢[PRAAx] lt i m)
    (high : Γ ⊢[PRAAx] neg (rationalLE (qnormSq (pairedValue Y i j)) (add T T))) :
    Γ ⊢[PRAAx] neg (rationalLE (qnormSq (pairedValue Y (pairedPeak Y m j) j)) T) := by
  have cap := paired_peak_bound Y j hi
  ipra_enter [low] with [high,cap]
  exact high.impE (transitive cap (rationalLE_add_nonneg low low))

#print axioms paired_norm
#print axioms coordinate_le_paired
#print axioms paired_peak_lt
#print axioms paired_upper
#print axioms paired_peak_bound
#print axioms paired_peak_above

end LeanProofs.IPRA.Analysis.RationalColumnPeak
