import IPRADerivations.Analysis.Integration.Quadrature.ReciprocalSubstitution.GaussianRationalReciprocalCells
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalHalfNinthProductLower
import IPRADerivations.Core.BinderTactics

/-! Reciprocal images of consecutive origin cells exhaust their
complete reversed interval with exact total width. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalReciprocalPartition

open_ipra
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianRationalLinearProduct (scalar_zero_code scalar_zero_add)
open GaussianRationalReciprocalCells (imageWidth subst_imageWidth image_width_read)
open RationalAlgebra (add_associative add_congr swap_tail)
open RationalArithmetic (add negative subst_add)
open RationalFiniteSum (sum term subst_sum sum_well_formed)
open RationalHalfNinthProductLower (add_negative_cancel)
open RationalNonnegativePowers (fraction_congr)
open RationalNormalForm (normalize_well_formed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def widthBody : PTm 2 :=
  let a := fstT (var 1)+var 0
  imageWidth (sndT (var 1)) a (succ a)

def widthSum (V A N : PTm n) : PTm n := sum widthBody N (pairT A V)
ipra_subst widthSum

theorem width_at (V A i : PTm n) : Γ ⊢[PRAAx]
    term widthBody i (pairT A V) ≐ imageWidth V (A+i) (succ (A+i)) := by
  simp only [term, inst2, widthBody, subst_imageWidth, subst_fstT, subst_sndT, PTm.subst_add,
    Syn.subst_var, ConciseIPRA.PTm.subst_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (imageWidth (var 0) (var 1+var 2) (succ (var 1+var 2)) : PTm 3)
    with [snd_pair A V, fst_pair A V, .eqRefl i]

private theorem width_recombines (V a b : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] add (imageWidth V a b) (fraction V b) ≐ fraction V a :=
  (add_congr (image_width_read V a b ha hab).eqSymm (.eqRefl _)).eqTrans
    ((swap_tail (fraction V a) (negative (fraction V b)) (fraction V b)).eqTrans
      (add_negative_cancel (fraction V a) (fraction V b) (normalize_well_formed _ _ ha)))

private theorem width_sum_compensated (V A N : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] add (widthSum V A N) (fraction V (A+N)) ≐ fraction V A := by
  ipra_qfind_at N with (add (widthSum (Syn.shift V) (Syn.shift A) (var 0))
    (fraction (Syn.shift V) (Syn.shift A+var 0)) ≐ fraction (Syn.shift V) (Syn.shift A))
    (by trivial) [subst_widthSum, subst_fraction, subst_add]
  · have zeroWidth := (RationalFiniteSum.sum_zero (Γ := Γ) widthBody (pairT A V)).eqTrans scalar_zero_code.eqSymm
    exact (add_congr zeroWidth (fraction_congr (.eqRefl _) (add_zero A))).eqTrans
      (scalar_zero_add (fraction V A) (normalize_well_formed _ _ hA))
  · ipra_step [ih] with [hA] using [subst_widthSum, subst_fraction, subst_add]
    let a := Syn.shift A
    let v := Syn.shift V
    let i : PTm (n+1) := var 0
    let Δ := (add (widthSum v a i) (fraction v (a+i)) ≐ fraction v a) :: Γ.map Fm.shift
    have ha := le_trans hA (le_add_right a i)
    have step := (RationalFiniteSum.sum_succ (Γ := Δ) widthBody i (pairT a v)).eqTrans
      (add_congr (.eqRefl _) (width_at v a i))
    have lower := fraction_congr (.eqRefl v) (add_succ (Γ := Δ) a i)
    have grouped := add_associative (Γ := Δ) (widthSum v a i) (imageWidth v (a+i) (succ (a+i))) (fraction v (succ (a+i)))
    have cell := width_recombines v (a+i) (succ (a+i)) ha (le_succ_self _)
    exact (add_congr step lower).eqTrans (grouped.eqTrans ((add_congr (.eqRefl _) cell).eqTrans ih))

/-- The sum of these literal finite reciprocal cell widths is the
width of the whole reversed interval, including the empty partition. -/
theorem width_sum_exact (V A N : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] widthSum V A N ≐ imageWidth V A (A+N) := by
  let terminal := fraction V (A+N)
  have positive := sum_well_formed (Γ := Γ) widthBody N (pairT A V)
  exact (add_negative_cancel (widthSum V A N) terminal positive).eqSymm.eqTrans
    ((add_congr (width_sum_compensated V A N hA) (.eqRefl _)).eqTrans
      (image_width_read V A (A+N) hA (le_add_right A N)))

#print axioms width_sum_exact

end LeanProofs.IPRA.Analysis.GaussianRationalReciprocalPartition
