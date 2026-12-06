import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowPeriodicCharacter
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedRealCharacterMargin
import IPRADerivations.Core.BinderTactics

/-! A fixed-conductor lower bound for the actual real-character reciprocal sums. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealReciprocalMargin

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open ChangedLevelUnitProducts (unit_project)
open GeneratedExponentTables (count subst_count)
open GeneratedRealCharacterDigits (squarePrincipal subst_squarePrincipal)
open GeneratedRealCharacterMargin (exactNumerator)
open GeneratedRealCharacterTable
  (positiveBody negativeBody signed_disjoint signed_identity signed_multiplicative signed_negative_unit)
open PrimeWindowPeriodicCharacter (quotient_divides quotient_le signed_rows)
open RetainedCharacterCycle (unitIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev four : PTm n := two*two

private theorem restrict_mul (M k o : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o) :
    let P := pw M k
    let Q := M*M
    let t := pairT P o
    Γ ⊢[PRAAx] realCharMulP positiveBody negativeBody Q t ⋏ realCharMulM positiveBody negativeBody Q t := by
  have hMul := signed_multiplicative (pw M k) o (Common.pos_of_one_le (pw_one_le hM k)) ho h
  have hp := rcc_mul_hyp_at positiveBody positiveBody positiveBody negativeBody negativeBody hMul.andE₁ (var 1) (var 0)
  have hm := rcc_mul_hyp_at negativeBody positiveBody negativeBody negativeBody positiveBody hMul.andE₂ (var 1) (var 0)
  refine .andI ?_ ?_
  · ipra_enter [hx, hy] with [hM, h4, hk, ho, h] using [dvd]
    have order := quotient_le _ _ hM hk
    have eqs := signed_rows _ _ _ (var 1 * var 0) hM h4 hk ho h
    dsimp only [pw] at *
    refine eqs.andE₁.eqSymm.eqTrans (Prf.impE (Prf.impE ?_ (lt_of_lt_of_le hx order)) (lt_of_lt_of_le hy order))
    simpa only [List.map_map, Syn.shift, subst_pairT, subst_ap2, PTm.subst_mul] using hp.wk.wk
  · ipra_enter [hx, hy] with [hM, h4, hk, ho, h] using [dvd]
    have order := quotient_le _ _ hM hk
    have eqs := signed_rows _ _ _ (var 1 * var 0) hM h4 hk ho h
    dsimp only [pw] at *
    refine eqs.andE₂.eqSymm.eqTrans (Prf.impE (Prf.impE ?_ (lt_of_lt_of_le hx order)) (lt_of_lt_of_le hy order))
    simpa only [List.map_map, Syn.shift, subst_pairT, subst_ap2, PTm.subst_mul] using hm.wk.wk

private theorem restrict_disjoint (M k o : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hk : Γ ⊢[PRAAx] le two k) :
    let t := pairT (pw M k) o
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (M*M)) ⟶
      le (inst2 positiveBody (var 0) (Syn.shift t)+inst2 negativeBody (var 0) (Syn.shift t)) one) := by
  have bound := rcc_bound_hyp_at positiveBody negativeBody (signed_disjoint (Γ := Γ) (pw M k) o) (var 0)
  have order := Order.shift_le (quotient_le M k hM hk)
  exact .allI (.impI (bound.wk.impE (lt_of_lt_of_le Prf.hyp0 order.wk)))

private theorem restrict_margin (M k o Y : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o)
    (hY : Γ ⊢[PRAAx] le (num 4*((M*M)*(M*M))) Y) :
    let P := pw M k
    let Q := M*M
    let T := (reciprocalCharacter positiveBody negativeBody).sum Y (pairT Y (pairT Q (pairT P o)))
    Γ ⊢[PRAAx] le (num 3*fact Y+num 8*Q*T.neg) (num 8*Q*T.pos) := by
  let P := pw M k
  let Q := M*M
  let t := pairT P o
  let u := unitIndex P o
  let v := rem u Q
  have h1 := le_of_lt hM
  have hP := Common.pos_of_one_le (pw_one_le h1 k)
  have hQ2 : Γ ⊢[PRAAx] le two Q :=
    le_trans hM (le_congr (one_mul M) (.eqRefl _) (mul_le_mul_right M h1))
  have hQ := Common.pos_of_two_le hQ2
  have hDiv := quotient_divides M k h1 hk
  have mul := restrict_mul M k o h1 h4 hk ho h
  have bound := restrict_disjoint M k o h1 hk
  have idP := signed_identity P o ho
  have idQ := signed_rows M k o one h1 h4 hk ho h
  have witness := signed_negative_unit P o ho
  have projected := unit_project hQ hDiv witness.andE₂.andE₁
  have hu : Γ ⊢[PRAAx] rem u P ≐ u := (Division.div_mod_of_lt hP witness.andE₁).andE₂
  have w := signed_rows M k o u h1 h4 hk ho h
  have vp : Γ ⊢[PRAAx] inst2 positiveBody v t ≐ zero :=
    w.andE₁.eqSymm.eqTrans ((congrInst2 positiveBody hu (.eqRefl t)).eqTrans witness.andE₂.andE₂.andE₁)
  have vn : Γ ⊢[PRAAx] inst2 negativeBody v t ≐ one :=
    w.andE₂.eqSymm.eqTrans ((congrInst2 negativeBody hu (.eqRefl t)).eqTrans witness.andE₂.andE₂.andE₂)
  exact real_char_finite_reciprocal_margin positiveBody negativeBody hQ2 mul.andE₁ mul.andE₂ bound
    (idQ.andE₁.eqSymm.eqTrans idP.andE₁) (idQ.andE₂.eqSymm.eqTrans idP.andE₂)
    projected (div_mod_at (x := u) hQ).andE₂ vp vn hY

private theorem signed_sum_eq (M k o Y : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o) :
    let P := pw M k
    let Q := M*M
    let T := (reciprocalCharacter positiveBody negativeBody).sum Y (pairT Y (pairT Q (pairT P o)))
    Γ ⊢[PRAAx] ((exactNumerator P o Y).pos ≐ T.pos) ⋏ ((exactNumerator P o Y).neg ≐ T.neg) := by
  let A := pairT Y (pairT (pw M k) (pairT (pw M k) o))
  let B := pairT Y (pairT (M*M) (pairT (pw M k) o))
  refine .andI (sum_congr_bounded _ _ A B Y ?_) (sum_congr_bounded _ _ A B Y ?_)
  · dsimp only [A, B]; ipra_enter [_hi] with [hM, h4, hk, ho, h] using [dvd]
    have rows := signed_rows _ _ _ (succ (var 0)) hM h4 hk ho h
    refine ((reciprocal_character_at _ (var 0) _ _).eqTrans (congrMul (perB_at _ _ _ _) (.eqRefl _))).eqTrans ?_
    exact (congrMul rows.andE₁ (.eqRefl _)).eqTrans
      ((reciprocal_character_at _ (var 0) _ _).eqTrans (congrMul (perB_at _ _ _ _) (.eqRefl _))).eqSymm
  · dsimp only [A, B]; ipra_enter [_hi] with [hM, h4, hk, ho, h] using [dvd]
    have rows := signed_rows _ _ _ (succ (var 0)) hM h4 hk ho h
    refine ((reciprocal_character_at _ (var 0) _ _).eqTrans (congrMul (perB_at _ _ _ _) (.eqRefl _))).eqTrans ?_
    exact (congrMul rows.andE₂ (.eqRefl _)).eqTrans
      ((reciprocal_character_at _ (var 0) _ _).eqTrans (congrMul (perB_at _ _ _ _) (.eqRefl _))).eqSymm

/-- The actual factorial-cleared reciprocal prefix of a generated real
character has the lower margin (3/(8M^2)) once the cutoff reaches
(4M^4), independently of the exponent (k). -/
theorem fixed_margin (M k o Y : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o)
    (hY : Γ ⊢[PRAAx] le (num 4*((M*M)*(M*M))) Y) :
    let T := exactNumerator (pw M k) o Y
    Γ ⊢[PRAAx] le (num 3*fact Y+num 8*(M*M)*T.neg) (num 8*(M*M)*T.pos) := by
  have low := restrict_margin M k o Y hM h4 hk ho h hY
  have same := signed_sum_eq M k o Y (le_of_lt hM) h4 hk ho h
  exact le_congr (congrAdd (.eqRefl _) (congrMul (.eqRefl _) same.andE₂.eqSymm))
    (congrMul (.eqRefl _) same.andE₁.eqSymm) low

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealReciprocalMargin
