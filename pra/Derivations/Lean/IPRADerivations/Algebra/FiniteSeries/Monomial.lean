import IPRADerivations.Algebra.FiniteSeries.TableSums
import IPRADerivations.Algebra.FiniteSeries.Constants

/-! # One-term tables at finite precision -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def monomialData (q F e V : PTm n) := pairT (pairT q F) (pairT e V)
omit [Coefficients] in
ipra_subst monomialData

def monomialBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  select (eqb (fstT b) (var 0)) (coeffZero (fstT a) (sndT a)) (sndT b)

theorem monomial_body (q F e V m : PTm n) :
    Γ ⊢[PRAAx] inst2 monomialBody m (monomialData q F e V) ≐
      select (eqb e m) (coeffZero q F) V := by
  ipra_eval [monomialBody,monomialData,subst_select,subst_eqb,subst_coeffZero]

/-- The first N coefficients of V times the indeterminate to the power e. -/
def jetMonomial (q F N e V : PTm n) := sequence monomialBody N (monomialData q F e V)
omit [Coefficients] in
ipra_subst jetMonomial [subst_sequence,subst_monomialData]

theorem jet_monomial_at (q F N e V m : PTm n) (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] entry (jetMonomial q F N e V) m ≐ select (eqb e m) (coeffZero q F) V :=
  (sequence_decode monomialBody hm).eqTrans (monomial_body _ _ _ _ _)

theorem jet_monomial_hit (q F N e V m : PTm n) (hm : Γ ⊢[PRAAx] lt m N)
    (he : Γ ⊢[PRAAx] e ≐ m) :
    Γ ⊢[PRAAx] entry (jetMonomial q F N e V) m ≐ V :=
  (jet_monomial_at _ _ _ _ _ _ hm).eqTrans (select_one _ _ _ (eqb_of_eq he))

theorem jet_monomial_miss (q F N e V m : PTm n) (hm : Γ ⊢[PRAAx] lt m N)
    (he : Γ ⊢[PRAAx] neg (e ≐ m)) :
    Γ ⊢[PRAAx] entry (jetMonomial q F N e V) m ≐ coeffZero q F :=
  (jet_monomial_at _ _ _ _ _ _ hm).eqTrans (select_zero _ _ _ (eqb_of_ne he))

theorem jet_monomial_congr (q F N : PTm n) {e e' V V' : PTm n}
    (he : Γ ⊢[PRAAx] e ≐ e') (hV : Γ ⊢[PRAAx] V ≐ V') :
    Γ ⊢[PRAAx] jetMonomial q F N e V ≐ jetMonomial q F N e' V' := by
  ipra_rw [he,hV] using [subst_jetMonomial]

theorem jet_monomial_zero (q F N e : PTm n) :
    Γ ⊢[PRAAx] jetMonomial q F N e (coeffZero q F) ≐ jetZero q F N := by
  apply sequence_congr_bounded monomialBody (var 1)
  ipra_enter [_hi] using [subst_monomialData,subst_coeffZero]
  ipra_scope i sh Δ shifting [e]
  refine (monomial_body _ _ _ _ _).eqTrans ?_
  ipra_cases (eq_or_ne e' i) as [same,diff]
  · exact select_one _ _ _ (eqb_of_eq same)
  · exact select_zero _ _ _ (eqb_of_ne diff)

theorem jet_monomial_out (q F N e V : PTm n) (h : Γ ⊢[PRAAx] le N e) :
    Γ ⊢[PRAAx] jetMonomial q F N e V ≐ jetZero q F N := by
  apply sequence_congr_bounded monomialBody (var 1)
  ipra_enter [hi] with [h] using [subst_monomialData,subst_coeffZero]
  refine (monomial_body _ _ _ _ _).eqTrans (select_zero _ _ _ (eqb_of_ne ?_))
  exact .impI (le_lt_absurd _ h.wk (lt_congr (.eqSymm .hyp0) (.eqRefl _) hi.wk))

private theorem monomial_constant (q F V i : PTm n) :
    Γ ⊢[PRAAx] inst2 monomialBody i (monomialData q F zero V) ≐
      inst2 constantBody i (constantData q F V) := by
  refine (monomial_body _ _ _ _ _).eqTrans ?_
  ipra_cases (zero_or_succ i) as [z,s]
  · ipra_rw [z,constant_zero] using [subst_inst2,subst_select,subst_eqb]
    exact select_one _ _ _ (eqb_of_eq (.eqRefl _))
  · ipra_rw [s,constant_succ] using [subst_inst2,subst_select,subst_eqb]
    exact select_zero _ _ _ (eqb_of_ne (.impI (succ_ne_zero' _ Prf.hyp0.eqSymm)))

theorem jet_monomial_const (q F N V : PTm n) :
    Γ ⊢[PRAAx] jetMonomial q F N zero V ≐ jetConst q F N V := by
  apply sequence_congr_bounded monomialBody constantBody
  ipra_enter [_hi] using [subst_monomialData,subst_constantData]
  exact monomial_constant _ _ _ _

#print axioms monomial_body
#print axioms jet_monomial_at
#print axioms jet_monomial_hit
#print axioms jet_monomial_miss
#print axioms jet_monomial_congr
#print axioms jet_monomial_zero
#print axioms jet_monomial_out
#print axioms jet_monomial_const

end LeanProofs.IPRA.Algebra.FiniteSeries
