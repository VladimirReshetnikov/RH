import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkAdditive

/-! A polynomial buffer has regular support if every live coefficient below
the cutoff really encodes a monomial. The invariant is stable under sums. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalSyntheticDivision (qadd_congr qzero_add qzero_canonical)
open GaussianRationalPolynomialBuffers (added zeros subst_zeros subst_added)
open GaussianRationalMonicReduction (subst_singleton)
open MinorSubst (linear_zero_coefficient linear_add_coefficient linearMonomial subst_linearMonomial
  linear_monomial_exponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def support (P J d U : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift J)) ⟶
    neg (exponentCoefficient (Syn.shift P) (Syn.shift J) (var 0) ≐ qzero) ⟶
    regular (Syn.shift d) (Syn.shift U) (var 0))
ipra_subst support [Syn.shift_subst,Syn.subst_shift,subst_regular,subst_exponentCoefficient,subst_qzero]

theorem support_at (P J d U x : PTm n) (h : Γ ⊢[PRAAx] support P J d U)
    (live : Γ ⊢[PRAAx] neg (exponentCoefficient P J x ≐ qzero)) :
    Γ ⊢[PRAAx] regular d U x := by
  ipra_cases (lt_or_le J x) as [out,inside] with [h,live]
  · exact .botE _ (live.impE (exponent_outside _ _ _ out))
  have hx := Order.lt_succ_of_le inside
  ipra_elim h at x with [hx,live] using [support,subst_regular,subst_exponentCoefficient,subst_qzero]

theorem support_zero (J d U : PTm n) : Γ ⊢[PRAAx] support (zeros (succ J)) J d U := by
  unfold support
  ipra_enter [_he,live] using [subst_zeros,subst_exponentCoefficient,subst_regular,subst_qzero]
  exact .botE _ (live.impE (linear_zero_coefficient _ _))

theorem support_constant (c d U : PTm n) :
    Γ ⊢[PRAAx] support (GaussianRationalMonicReduction.singleton c) zero d U := by
  unfold support
  ipra_enter [he,_live] using [subst_exponentCoefficient,subst_qzero,subst_singleton,subst_regular]
  ipra_rw [le_antisymm (Common.le_of_lt_succ he) (zero_le _)] using [subst_regular]
  exact regular_zero _ _

theorem support_monomial (c j H d U : PTm n) (hj : Γ ⊢[PRAAx] le j H)
    (h : Γ ⊢[PRAAx] regular d U j) :
    Γ ⊢[PRAAx] support (linearMonomial c j H) H d U := by
  unfold support
  ipra_enter [_he,live] with [hj,h] using
    [subst_linearMonomial,subst_exponentCoefficient,subst_regular,subst_qzero]
  ipra_rw [linear_monomial_exponent _ _ _ _ hj live] using [subst_regular]
  exact h

theorem support_sum (P Q J d U : PTm n) (ha : Γ ⊢[PRAAx] support P J d U)
    (hb : Γ ⊢[PRAAx] support Q J d U) : Γ ⊢[PRAAx] support (added P Q (succ J)) J d U := by
  unfold support
  ipra_enter [_he,live] with [ha,hb] using
    [subst_support,subst_added,subst_exponentCoefficient,subst_qzero,subst_regular]
  ipra_scope e sh Δ shifting [P,Q,J]
  ipra_cases (eq_or_ne (exponentCoefficient P' J' e) qzero) as [z,nz] with [ha,hb,live]
  · refine support_at _ _ _ _ _ hb (.impI (live.wk.impE ?_))
    exact (linear_add_coefficient _ _ _ _).eqTrans
      ((qadd_congr z.wk Prf.hyp0).eqTrans (qzero_add _ qzero_canonical))
  · exact support_at _ _ _ _ _ ha nz

#print axioms support_at
#print axioms support_zero
#print axioms support_constant
#print axioms support_monomial
#print axioms support_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
