import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPart

/-! Use a single scaled combination of matrix coefficients. Its
oriented residual and the reverse conjugate sum to twice the
residual for the Hermitian model. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table_lookup subst_table)
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd)
open GaussianRationalConjugation (point point_congr point_mul point_sub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_add)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open SpreadGramError (quotient subst_quotient real_fraction real_natural sub_congr)
open SpreadClassPairing (reflect)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledEntry : PTm 3 :=
  qmul (naturalPoint (fstT (var 2))) (cell (sndT (var 2)) (var 0) (var 1))

def dilate (A d s : PTm n) := GaussianRationalFiberVandermonde.table scaledEntry d d (pairT s A)

ipra_subst dilate

theorem dilate_at (A d s i j : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (dilate A d s) i j ≐ qmul (naturalPoint s) (cell A i j) := by
  refine (table_lookup scaledEntry _ _ _ _ _ hi hj).eqTrans ?_
  simp only [scaledEntry,subst_qmul,subst_naturalPoint,subst_cell,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  refine qmul_congr ?_ ?_
  · ipra_congr (naturalPoint (var 0) : PTm 1) with [fst_pair s A]
  · ipra_rw [snd_pair s A] using [subst_cell]

theorem reverse_quotient (t s x y u : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (hx : Γ ⊢[PRAAx] point x ≐ u) :
    Γ ⊢[PRAAx] point (quotient t x (qmul (naturalPoint s) y)) ≐
      quotient t u (qmul (naturalPoint s) (point y)) :=
  (point_mul _ _).eqTrans (qmul_congr (real_fraction t ht)
    ((point_sub _ _).eqTrans (sub_congr hx ((point_mul _ _).eqTrans
      (qmul_congr (real_natural s) (.eqRefl _))))))

theorem oriented_mean (t c x y z : PTm n) :
    let a := quotient t x (qmul (naturalPoint (c+c)) y)
    let b := quotient t x (qmul (naturalPoint (c+c)) (point z))
    let u := quotient t x (reflect c y z)
    Γ ⊢[PRAAx] qadd a b ≐ qadd u u := by
  intro a b u
  have e := (natural_point_add (Γ := Γ) c c).eqSymm
  have scale (v : PTm n) := qmul_congr (.eqRefl (SpreadGramError.unitFraction t))
    (sub_congr (.eqRefl x) (qmul_congr e (.eqRefl v)))
  refine (qadd_congr (scale y) (scale (point z))).eqTrans ?_
  unfold u quotient reflect
  ipra_gauss_eq

#print axioms dilate_at
#print axioms reverse_quotient
#print axioms oriented_mean

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
