import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelCorrectionName
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelEulerFactorLower
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteLowerProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalProductAlgebra
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics

/-! The finite correction loses at most one factor four per positive
index up to the level quotient. All later factors are exactly one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelCorrectionLower

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB inst2_e)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP_01)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gauss dvd_le')
open GaussianCoefficientNameBounds (unit)
open GaussianEulerCorrection (correctionRows factor_at factor_active factor_inactive mask_cases active_prime)
open GaussianRationalFiniteProduct (qprod product_split product_singleton product_canonical product_index_congr
  product_congr_bounded offset_at)
open GaussianRationalFiniteLowerProduct (factorsLower uniform_product_lower)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qone_canonical subst_qone)
open ChangedLevelCorrectionName (nameF data name_at clock)
open ChangedLevelEulerFactorLower (named_factor_lower named_factor_one_of_nonunit)
open ChangedLevelNamedFactorTable (table table_factor_at subst_table)
open GeneratedExponentTables (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unit_lower : Γ ⊢[PRAAx] lower (qone : PTm n) one (num 4) :=
  LargeValueStep.lower_weaken qone one (num 4) (one+one) two
    (by ipra_le!) Common.one_le_two (by ipra_le!) LargeValueStep.one_lower

private theorem mask_divides (Q p : PTm n) (h : Γ ⊢[PRAAx] inst2 eB p Q ≐ one) :
    Γ ⊢[PRAAx] dvd p Q := by
  rw [inst2_e] at h
  ipra_rcases (isP_01 p) as zeroP | oneP with [h]
  · exact succ_ne_zero' _ (h.eqSymm.eqTrans (mul_eq_zero_of_left zeroP))
  · ipra_rw [oneP, one_mul] at h
    exact Common.eq_of_eqb h

private theorem mask_row_lower (s q m j a b u v den p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j (count q))
    (hs : Γ ⊢[PRAAx] le (num 26) s) (hb : Γ ⊢[PRAAx] le one b)
    (hσ : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hp : Γ ⊢[PRAAx] lt p (succ (q*m))) :
    Γ ⊢[PRAAx] lower (inst2 correctionRows p (pairT (q*m) (table s q m j a b u v den))) one (num 4) := by
  ipra_rcases (mask_cases (q*m) p) as off | on with [hq, hj, hs, hb, hσ, hd, hp]
  · ipra_rw [factor_at, factor_inactive _ _ _ off]
    exact unit_lower
  · ipra_rw [factor_at, factor_active _ _ _ on, table_factor_at s q m j a b u v den p hp]
    exact named_factor_lower s q j p a b u v den hq hj hs hb hσ (active_prime (q*m) p on) hd

private theorem mask_row_late (s q m j a b u v den p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m) (hj : Γ ⊢[PRAAx] lt j (count q))
    (hp : Γ ⊢[PRAAx] lt p (succ (q*m))) (late : Γ ⊢[PRAAx] lt m p) :
    Γ ⊢[PRAAx] inst2 correctionRows p (pairT (q*m) (table s q m j a b u v den)) ≐ qone := by
  ipra_rcases (mask_cases (q*m) p) as off | on with [hq, hm, hj, hp, late]
  · ipra_rw [factor_at, factor_inactive _ _ _ off]
  · have ppos := Common.pos_of_two_le (active_prime (q*m) p on)
    have nonunit : (inst2 eB p (q*m) ≐ one) :: Γ ⊢[PRAAx] neg (gcd p q ≐ one) := .impI
      (le_lt_absurd _ (dvd_le' ppos.wk (gauss ppos.wk Prf.hyp0 (mask_divides _ p on).wk)
        (Common.pos_of_one_le hm.wk)) late.wk)
    ipra_rw [factor_at, factor_active _ _ _ on, table_factor_at s q m j a b u v den p hp]
    exact named_factor_one_of_nonunit s q j p a b u v den hq hj nonunit

private theorem first_row_one (Q Z : PTm n) :
    Γ ⊢[PRAAx] qprod correctionRows one (pairT Q Z) ≐ qone := by
  have row : Γ ⊢[PRAAx] inst2 correctionRows zero (pairT Q Z) ≐ qone := by
    ipra_rcases (mask_cases Q zero) as off | on
    · ipra_rw [factor_at, factor_inactive _ _ _ off]
    · exact le_lt_absurd _ (active_prime Q zero on) Common.one_le_two
  ipra_rw [product_singleton, GaussianTranslatedNonconstant.recode_congr row,
    GaussianTranslatedNonconstant.recode_eq _ qone_canonical]

/-- On a half-plane query, the original correction has the lower
bound 2^(-2m) from the exact quotient m. -/
theorem named_correction_lower (r q m j a b u v den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m) (hj : Γ ⊢[PRAAx] lt j (count q))
    (hr : Γ ⊢[PRAAx] le (num 26) r) (hb : Γ ⊢[PRAAx] le one b)
    (hσ : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] lower (ap2 nameF r (data q m j a b u v den)) one (unit (two*m)) := by
  let Q := q*m
  let s := clock r q m
  let Z := table s q m j a b u v den
  let x := pairT Q Z
  let t := correctionRows
  let A := monus Q m
  have hs : Γ ⊢[PRAAx] le (num 26) s := le_trans hr (ChangedLevelCorrectionName.clock_later r q m)
  have cut : Γ ⊢[PRAAx] le m Q :=
    le_congr (one_mul m) (.eqRefl _) (mul_le_mul_right m hq)
  have boundedPrefix : Γ ⊢[PRAAx] factorsLower (offB t) m (pairT one x) (num 4) := by
    unfold factorsLower
    ipra_enter [hi] with [hq, hj, hs, hb, hσ, hd, cut] using [Q, PTm.subst_mul, subst_count]
    ipra_scope i sh _ shifting [q, m, j, s, a, b, u, v, den]
    let Δ := lt i m' :: Γ.map Fm.shift
    have within : Δ ⊢[PRAAx] lt (one+i) (succ (q'*m')) :=
      Order.lt_succ_of_le (le_trans (le_congr ((succ_eq_add_one i).eqTrans (add_comm i one)) (.eqRefl _) hi) cut)
    have row := mask_row_lower s' q' m' j' a' b' u' v' den' (one+i) hq hj hs hb hσ hd within
    have read := offset_at (Γ := Δ) t one i (pairT (q'*m') (table s' q' m' j' a' b' u' v' den'))
    simpa only [Δ,x,Q,Z,t,i,q',m',j',s',a',b',u',v',den',one,Fm.shift,Syn.shift,sh,subst_pairT,
      PTm.subst_mul,subst_table,PTm.subst_num,PTm.subst_succ,PTm.subst_zero] using
      lower_congr read.eqSymm (.eqRefl _) (.eqRefl _) row
  have headBound := uniform_product_lower (offB t) m (pairT one x) (num 4) (by ipra_le!) boundedPrefix
  have samePrefix : Γ ⊢[PRAAx] qprod t (succ m) x ≐ qprod (offB t) m (pairT one x) := by
    have step : Γ ⊢[PRAAx] succ m ≐ one+m := by ipra_ring
    ipra_rw [product_index_congr t step (.eqRefl x), product_split, first_row_one,
      GaussianRationalPowerAlgebra.qmul_commutative qone _,
      GaussianReciprocalHorner.qmul_one_right _ (product_canonical _ _ _)]
  have ending : Γ ⊢[PRAAx] qprod (offB t) A (pairT (succ m) x) ≐ qone := by
    refine (product_congr_bounded (offB t) (qone : PTm 2) A (pairT (succ m) x) zero ?_).eqTrans
      (GaussianRationalProductAlgebra.constant_one_product A zero)
    ipra_enter [hi] with [hq, hm, hj, cut] using [Q, PTm.subst_mul, subst_count]
    ipra_scope i sh _ shifting [q, m, j, s, a, b, u, v, den]
    let Δ := lt i (Syn.shift A) :: Γ.map Fm.shift
    have pLate : Δ ⊢[PRAAx] lt m' (succ m'+i) := le_add_right _ _
    have inRange : Δ ⊢[PRAAx] lt (succ m'+i) (succ (q'*m')) := by
      have top := (congrSucc (eq_add_of_le cut)).eqTrans (succ_add m' (monus (q'*m') m')).eqSymm
      have small : Δ ⊢[PRAAx] lt i (monus (q'*m') m') := by
        simpa only [Δ,A,Q,i,q',m',sh,Syn.shift,PTm.subst_monus,PTm.subst_mul] using hi
      exact le_congr (add_succ (succ m') i) top.eqSymm (add_le_add_left (succ m') small)
    have read := offset_at (Γ := Δ) t (succ m') i (pairT (q'*m') (table s' q' m' j' a' b' u' v' den'))
    have row := mask_row_late s' q' m' j' a' b' u' v' den' (succ m'+i) hq hm hj inRange pLate
    rw [show inst2 (qone : PTm 2) (var 0 : PTm (n+1)) zero = qone by simp [inst2]]
    simpa only [Δ,A,x,Q,Z,t,i,q',m',j',s',a',b',u',v',den',one,Fm.shift,Syn.shift,sh,subst_pairT,
      PTm.subst_mul,subst_table,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subst_inst2,subst_qone] using
      read.eqTrans row
  have range : Γ ⊢[PRAAx] succ Q ≐ succ m+A := by ipra_lc natEq (eq_add_of_le cut)
  have four : Γ ⊢[PRAAx] num 4 ≐ pw two two := (pw_numeral 2 2).eqSymm
  have power : Γ ⊢[PRAAx] pw (num 4) m ≐ unit (two*m) := by
    unfold unit
    ipra_rw [four, pw_pow two two m]
  ipra_rw [name_at, product_index_congr t range (.eqRefl x), product_split, ending,
    GaussianReciprocalHorner.qmul_one_right _ (product_canonical _ _ _), samePrefix, ← power]
  exact headBound

#print axioms named_correction_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelCorrectionLower
