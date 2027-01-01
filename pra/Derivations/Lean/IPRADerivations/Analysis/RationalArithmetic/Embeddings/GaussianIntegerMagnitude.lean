import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianIntegerCellBounds
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalNonzero

/-! # Magnitudes of integer cells

An integer cell lies on the real axis and has denominator one.
Its weighted product with its conjugate can therefore be read
directly as a natural number. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianIntegerCell

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open GaussianRationalConjugation (point)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul)
open GaussianRationalPowerAlgebra (commute_nested)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q : PTm n}

def mag (q : PTm n) := zabs (numeratorOf (fstT q))

ipra_subst mag [subst_zabs,subst_numeratorOf,subst_fstT]

theorem mag_square (hq : Γ ⊢[PRAAx] isIntCell q) :
    Γ ⊢[PRAAx] qmul q (point q) ≐ naturalPoint (mag q * mag q) :=
  (qmul_congr (.eqRefl q) (isIntCell_point hq)).eqTrans (isIntCell_sq hq)

theorem mag_square_weighted (t : PTm n) (hq : Γ ⊢[PRAAx] isIntCell q) :
    Γ ⊢[PRAAx] qmul q (qmul (naturalPoint t) (point q)) ≐ naturalPoint (t * (mag q * mag q)) :=
  (commute_nested q (naturalPoint t) (point q)).eqTrans
    ((qmul_congr (.eqRefl _) (mag_square hq)).eqTrans (natural_point_mul _ _))

theorem eq_zero_of_mag_zero (hq : Γ ⊢[PRAAx] isIntCell q) (hm : Γ ⊢[PRAAx] mag q ≐ zero) :
    Γ ⊢[PRAAx] q ≐ qzero :=
  hq.andE₂.eqTrans ((RationalGaussianEmbedding.zero_iff _).iffMpr
    ((RationalNonzero.zero_iff_zabs _).iffMpr hm))

theorem mag_zero_of_eq_zero (hq : Γ ⊢[PRAAx] isIntCell q) (hz : Γ ⊢[PRAAx] q ≐ qzero) :
    Γ ⊢[PRAAx] mag q ≐ zero :=
  (RationalNonzero.zero_iff_zabs _).iffMp
    ((RationalGaussianEmbedding.zero_iff _).iffMp (hq.andE₂.eqSymm.eqTrans hz))

theorem mag_positive (hq : Γ ⊢[PRAAx] isIntCell q) (nz : Γ ⊢[PRAAx] neg (q ≐ qzero)) :
    Γ ⊢[PRAAx] le one (mag q) :=
  .orE (zero_or_succ (mag q)) (.botE _ (nz.wk.impE (eq_zero_of_mag_zero hq.wk Prf.hyp0)))
    (Order.zero_lt_of_eq_succ Prf.hyp0)

#print axioms subst_mag
#print axioms mag_square
#print axioms mag_square_weighted
#print axioms eq_zero_of_mag_zero
#print axioms mag_zero_of_eq_zero
#print axioms mag_positive

end LeanProofs.IPRA.Analysis.GaussianIntegerCell
