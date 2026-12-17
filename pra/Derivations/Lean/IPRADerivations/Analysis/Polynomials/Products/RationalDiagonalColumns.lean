import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicBasisTest
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalWeightedCompanion
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalPolynomialDiagonal
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalScalarCompression
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedColumns

/-! # Integral polynomial diagonal changes

Resizing a scalar column copies its entries or inserts zeros. The first
t diagonal entries use this polynomial and the rest use one. A common
weight on the two polynomials therefore controls the whole table. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt)
open LeanProofs.IPRA.Foundations.BoundedFormulas (sg_of_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArithmetic (select_one select_zero)
open RationalConstantMatrix (buffer_before buffer_last)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarOne)
open RationalIntegralColumns (tailColumns tailRow weightedTail weightedRow)
open RationalPolynomialBuffersGaussianEmbedding (pad_lookup pad_coefficient_before
  pad_coefficient_after pad_tail_range zeros_lookup)
open RationalScalarRows (resize subst_resize unpack unpack_at rows)
open RationalWeightedLocal (weighted subst_weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p b X R V m d i j t l : PTm n}

/-- Even when the requested width is smaller than m, each entry read
in the declared range is either a padding zero or a source entry. -/
theorem resize_entry (R m : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ d)) :
    let j := monus i (monus (succ d) m)
    Γ ⊢[PRAAx] entry (resize R m d) i ≐ scalarZero ⋎
      (lt j m ⋏ entry (resize R m d) i ≐ cell R j zero) := by
  intro j
  let t := monus (succ d) m
  let C := unpack R m
  have len : Γ ⊢[PRAAx] length C ≐ m := sequence_length _ _ _
  have room : Γ ⊢[PRAAx] lt i (t+length C) :=
    lt_congr (.eqRefl _) ((add_comm m t).eqTrans (congrAdd (.eqRefl _) len.eqSymm))
      (lt_of_lt_of_le hi (Common.le_add_monus _ _))
  have e := pad_lookup C t i room
  ipra_cases (lt_or_le i t) as [early,late] with [e,room,len]
  · exact .orI₁ (e.eqTrans (pad_coefficient_before _ _ _ early))
  · have hj := lt_congr (.eqRefl _) len (pad_tail_range _ _ _ late room)
    exact .orI₂ (.andI hj ((e.eqTrans (pad_coefficient_after _ _ _ late)).eqTrans (unpack_at R m j hj)))

theorem integral_resize (d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] RationalIntegralCompanion.rows p R m) :
    Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p (resize R m d) (succ d) := by
  unfold RationalIntegralBuffers.coefficients
  ipra_enter [hi] with [hp,hr] using [subst_prime,RationalIntegralCompanion.subst_rows,subst_resize]
  ipra_scope i sh Δ shifting [R,m]
  ipra_cases (resize_entry R' m' hi) as [z,e] with [hp,hr]
  · exact RationalIntegralBuffers.transfer _ z (RationalPolynomialPrimeIntegral.zero_integral _ hp)
  · exact RationalIntegralBuffers.transfer _ e.andE₂ (RationalIntegralCompanion.get _ _ _ _ hr e.andE₁)

theorem weighted_resize (d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] RationalWeightedCompanion.rows p b R m) :
    Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p b (resize R m d) (succ d) := by
  unfold RationalWeightedLocal.coefficients
  ipra_enter [hi] with [hp,hr] using [subst_prime,RationalWeightedCompanion.subst_rows,subst_resize]
  ipra_scope i sh Δ shifting [R,m]
  ipra_cases (resize_entry R' m' hi) as [z,e] with [hp,hr]
  · exact RationalWeightedLocal.congr _ (.eqRefl _) z (RationalWeightedLocal.empty _ _ hp)
  · exact RationalWeightedLocal.congr _ (.eqRefl _) e.andE₂ (RationalWeightedCompanion.get _ _ _ _ _ hr e.andE₁)

theorem integral_resize_rows (d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p V m) :
    Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p (resize (rows V m) m d) (succ d) :=
  integral_resize d hp (RationalMonicBasisTest.field _ _ _ hv)

theorem weighted_resize_rows (d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p b V m) :
    Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p b (resize (rows V m) m d) (succ d) :=
  weighted_resize d hp (RationalWeightedCompanion.field _ _ _ _ hv)

/-- A nonconstant entry can occur only in a column before t. -/
theorem diagonal_entry (X t : PTm n) {u : PTm n}
    (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] lt j l) (hu : Γ ⊢[PRAAx] lt u (succ d)) :
    let e := entry (cell (diagonal X d t l) i j) u
    Γ ⊢[PRAAx] e ≐ scalarZero ⋎ (e ≐ scalarOne ⋎ (lt j t ⋏ e ≐ entry X u)) := by
  intro e
  have read := lookup X d t l i j hi hj
  unfold coordinate at read
  ipra_cases (eq_or_ne i j) as [eq,ne] with [read,hu]
  · have diag := read.eqTrans (select_one _ _ _ (eqb_of_eq eq))
    ipra_cases (lt_or_le i t) as [early,late] with [eq,diag,hu]
    · exact .orI₂ (.orI₂ (.andI (lt_congr eq (.eqRefl _) early)
        (entry_congr (diag.eqTrans (select_one _ _ _ (sg_lt early))) (.eqRefl _))))
    · have oneAt := entry_congr (diag.eqTrans (select_zero _ _ _ (sg_of_zero late))) (.eqRefl u)
      ipra_cases (lt_or_le u d) as [before,last] with [oneAt,hu]
      · exact .orI₁ (oneAt.eqTrans (buffer_before _ _ _ before))
      · have endAt := le_antisymm (Common.le_of_lt_succ hu) last
        exact .orI₂ (.orI₁ (oneAt.eqTrans ((entry_congr (.eqRefl _) endAt).eqTrans (buffer_last _ _))))
  · exact .orI₁ ((entry_congr (read.eqTrans (select_zero _ _ _ (eqb_of_ne ne))) (.eqRefl _)).eqTrans
      (zeros_lookup _ _ hu))

/-- A tail starting at k only needs the coefficients of X when k < t. -/
theorem integral_tail (t k l : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] lt k t ⟶ RationalIntegralBuffers.coefficients p X (succ d)) :
    Γ ⊢[PRAAx] tailColumns p (diagonal X d t l) l k l d := by
  unfold tailColumns tailRow RationalIntegralBuffers.coefficients
  ipra_enter [hi,hj,hk,hu] with [hp,hx] using [subst_prime,subst_diagonal,subst_cell,
    RationalIntegralBuffers.subst_coefficients]
  let sh (x : PTm n) := Syn.shift (Syn.shift (Syn.shift x))
  ipra_cases (diagonal_entry (sh X) (sh t) hi hj hu) as [z,other] with [hp,hx,hk,hu]
  · exact RationalIntegralBuffers.transfer _ z (RationalIntegralBuffers.integer _ _ hp)
  ipra_cases other as [o,x] with [hp,hx,hk,hu]
  · exact RationalIntegralBuffers.transfer _ o (RationalIntegralBuffers.integer _ _ hp)
  exact RationalIntegralBuffers.transfer _ x.andE₂
    (RationalIntegralBuffers.get _ _ _ _ (hx.impE (lt_of_le_of_lt hk x.andE₁)) hu)

theorem weighted_tail (t k l : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] weighted p b scalarOne)
    (hx : Γ ⊢[PRAAx] lt k t ⟶ RationalWeightedLocal.coefficients p b X (succ d)) :
    Γ ⊢[PRAAx] weightedTail p b (diagonal X d t l) l k l d := by
  unfold weightedTail weightedRow RationalWeightedLocal.coefficients
  ipra_enter [hi,hj,hk,hu] with [hp,hb,hx] using [subst_prime,subst_diagonal,subst_cell,
    subst_weighted,subst_scalarOne,RationalWeightedLocal.subst_coefficients]
  let sh (x : PTm n) := Syn.shift (Syn.shift (Syn.shift x))
  ipra_cases (diagonal_entry (sh X) (sh t) hi hj hu) as [z,other] with [hp,hb,hx,hk,hu]
  · exact RationalWeightedLocal.congr _ (.eqRefl _) z (RationalWeightedLocal.empty _ _ hp)
  ipra_cases other as [o,x] with [hb,hx,hk,hu]
  · exact RationalWeightedLocal.congr _ (.eqRefl _) o hb
  exact RationalWeightedLocal.congr _ (.eqRefl _) x.andE₂
    (RationalWeightedLocal.get _ _ _ _ _ (hx.impE (lt_of_le_of_lt hk x.andE₁)) hu)

theorem integral_columns (t l : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p X (succ d)) :
    Γ ⊢[PRAAx] tailColumns p (diagonal X d t l) l zero l d :=
  integral_tail t zero l hp (.impI hx.wk)

theorem weighted_columns (t l : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] weighted p b scalarOne)
    (hx : Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p b X (succ d)) :
    Γ ⊢[PRAAx] weightedTail p b (diagonal X d t l) l zero l d :=
  weighted_tail t zero l hp hb (.impI hx.wk)

#print axioms integral_resize_rows
#print axioms weighted_resize_rows
#print axioms integral_columns
#print axioms weighted_columns

end LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal
