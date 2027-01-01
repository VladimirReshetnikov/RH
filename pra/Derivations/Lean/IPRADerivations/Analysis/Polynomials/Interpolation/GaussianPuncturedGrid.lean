import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalGridCoefficientEquality
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialBuffers
import IPRADerivations.Core.Chain

/-! # Interpolation away from zero

An identity obtained by cancelling a power of the parameter may
only hold at nonzero points. Append a zero coefficient to both
polynomials. The two products by the variable now agree at zero
as well, so ordinary grid interpolation recovers every coefficient. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianPuncturedGrid

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint point_canonical)
open GaussianRationalGridCoefficientEquality (gridEqual coefficient_recode_equal)
open GaussianRationalHorner (qzero canonical evaluate subst_qzero subst_canonical subst_evaluate)
open GaussianRationalLinearProduct (padded_inside)
open GaussianRationalPolynomialBuffers (appendZero subst_appendZero append_evaluation
  append_lookup append_length)
open GaussianRationalSyntheticDivision (qmul_zero_right qmul_congr)
open GaussianTranslatedNonconstant (recode recode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C D N z i : PTm n}

def agree (C D : PTm n) :=
  Fm.all (canonical (var 0) ⟶ neg (var 0 ≐ qzero) ⟶
    evaluate (Syn.shift C) (var 0) ≐ evaluate (Syn.shift D) (var 0))

ipra_subst agree [Syn.subst_shift,Syn.shift_subst,subst_canonical,subst_qzero,subst_evaluate]

theorem agree_at (h : Γ ⊢[PRAAx] agree C D) (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] neg (z ≐ qzero)) :
    Γ ⊢[PRAAx] evaluate C z ≐ evaluate D z := by
  ipra_elim h at z with [hc,hz] using [agree,subst_canonical,subst_qzero,subst_evaluate]

theorem append_at (h : Γ ⊢[PRAAx] agree C D) (hc : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] evaluate (appendZero C) z ≐ evaluate (appendZero D) z := by
  refine ipra_chain [append_evaluation C z,?_,← append_evaluation D z]
  refine .orE (eq_or_ne z qzero) ?_ (qmul_congr (agree_at h.wk hc.wk Prf.hyp0) (.eqRefl _))
  exact ipra_chain [qmul_congr (.eqRefl _) Prf.hyp0,qmul_zero_right _,← qmul_zero_right _,
    ← qmul_congr (.eqRefl _) Prf.hyp0]

theorem append_grid (N : PTm n) (h : Γ ⊢[PRAAx] agree C D) :
    Γ ⊢[PRAAx] gridEqual (appendZero C) (appendZero D) N := by
  ipra_enter [_hi] with [h] using [gridEqual,subst_agree,subst_evaluate,subst_gridPoint,subst_appendZero]
  exact append_at h (point_canonical _)

private theorem append_preserves (hc : Γ ⊢[PRAAx] length C ≐ succ N)
    (hi : Γ ⊢[PRAAx] le i N) : Γ ⊢[PRAAx] entry (appendZero C) i ≐ entry C i := by
  have e := lt_congr (.eqRefl i) hc.eqSymm (Order.lt_succ_of_le hi)
  exact (append_lookup _ _ (le_of_lt e)).eqTrans (padded_inside _ _ _ e)

theorem coefficient (hc : Γ ⊢[PRAAx] length C ≐ succ N)
    (hd : Γ ⊢[PRAAx] length D ≐ succ N) (h : Γ ⊢[PRAAx] agree C D)
    (hi : Γ ⊢[PRAAx] le i N) : Γ ⊢[PRAAx] recode (entry C i) ≐ recode (entry D i) :=
  (recode_congr (append_preserves hc hi)).eqSymm.eqTrans
    ((coefficient_recode_equal _ _ _ _ ((append_length C).eqTrans (congrSucc hc))
      ((append_length D).eqTrans (congrSucc hd)) (append_grid _ h) (le_trans hi (le_succ_self _))).eqTrans
      (recode_congr (append_preserves hd hi)))

#print axioms subst_agree
#print axioms agree_at
#print axioms append_at
#print axioms append_grid
#print axioms coefficient

end LeanProofs.IPRA.Analysis.GaussianPuncturedGrid
