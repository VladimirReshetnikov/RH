import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowPeriodicCharacter
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedRealCharacterMargin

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
  let P := pw M k
  let Q := M*M
  let t := pairT P o
  let sh (a : PTm n) := Syn.shift (Syn.shift a)
  let x : PTm (n+2) := var 1
  let y : PTm (n+2) := var 0
  let Δ := lt y (sh Q) :: lt x (sh Q) :: (Γ.map Fm.shift).map Fm.shift
  let T := sh t
  have hP := Common.pos_of_one_le (pw_one_le hM k)
  have hMul := signed_multiplicative P o hP ho h
  have hp := rcc_mul_hyp_at positiveBody positiveBody positiveBody negativeBody negativeBody hMul.andE₁ x y
  have hm := rcc_mul_hyp_at negativeBody positiveBody negativeBody negativeBody positiveBody hMul.andE₂ x y
  have hM' : Δ ⊢[PRAAx] le one (sh M) := (Order.shift_one_le (Order.shift_one_le hM)).wk.wk
  have h4' : Δ ⊢[PRAAx] dvd four (sh M) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, dvd, subst_ap2, Fm.subst_eq, PTm.subst_zero,
      PTm.subst_mul, PTm.subst_succ] using h4.shift.shift.wk.wk
  have hk' : Δ ⊢[PRAAx] le two (sh k) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_le, PTm.subst_succ, PTm.subst_zero] using hk.shift.shift.wk.wk
  have ho' : Δ ⊢[PRAAx] lt (sh o) (count (pw (sh M) (sh k))) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_lt, subst_count, subst_ap2] using ho.shift.shift.wk.wk
  have h' : Δ ⊢[PRAAx] squarePrincipal (pw (sh M) (sh k)) (sh o) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_squarePrincipal, subst_ap2] using h.shift.shift.wk.wk
  have order : Δ ⊢[PRAAx] le (sh Q) (sh P) :=
    (Order.shift_le (Order.shift_le (quotient_le M k hM hk))).wk.wk
  have hx := lt_of_lt_of_le (Prf.hyp1 : Δ ⊢[PRAAx] lt x (sh Q)) order
  have hy := lt_of_lt_of_le (Prf.hyp0 : Δ ⊢[PRAAx] lt y (sh Q)) order
  have eqs : Δ ⊢[PRAAx] (inst2 positiveBody (rem (x*y) (sh P)) T ≐ inst2 positiveBody (rem (x*y) (sh Q)) T) ⋏
      (inst2 negativeBody (rem (x*y) (sh P)) T ≐ inst2 negativeBody (rem (x*y) (sh Q)) T) := by
    simpa only [T,t,P,Q,sh,Syn.shift,subst_pairT,subst_ap2,PTm.subst_mul] using
      signed_rows (sh M) (sh k) (sh o) (x*y) hM' h4' hk' ho' h'
  exact .andI (.allI (.allI (.impI (.impI (eqs.andE₁.eqSymm.eqTrans (hp.wk.wk.impE hx |>.impE hy))))))
    (.allI (.allI (.impI (.impI (eqs.andE₂.eqSymm.eqTrans (hm.wk.wk.impE hx |>.impE hy))))))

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
  let P := pw M k
  let Q := M*M
  let t := pairT P o
  let A := pairT Y (pairT P t)
  let B := pairT Y (pairT Q t)
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift Y) :: Γ.map Fm.shift
  let y := Syn.shift Y
  let S := Syn.shift P
  let R := Syn.shift Q
  let T := Syn.shift t
  have hhM : Δ ⊢[PRAAx] le one (Syn.shift M) := (Order.shift_one_le hM).wk
  have hh4 : Δ ⊢[PRAAx] dvd four (Syn.shift M) := by
    simpa only [Δ, Fm.shift, Syn.shift, dvd, subst_ap2, Fm.subst_eq, PTm.subst_zero,
      PTm.subst_mul, PTm.subst_succ] using h4.shift.wk
  have hhk : Δ ⊢[PRAAx] le two (Syn.shift k) := by
    simpa only [Δ, Fm.shift, Syn.shift, subst_le, PTm.subst_succ, PTm.subst_zero] using hk.shift.wk
  have hho : Δ ⊢[PRAAx] lt (Syn.shift o) (count (pw (Syn.shift M) (Syn.shift k))) := by
    simpa only [Δ, Fm.shift, Syn.shift, subst_lt, subst_count, subst_ap2] using ho.shift.wk
  have hhs : Δ ⊢[PRAAx] squarePrincipal (pw (Syn.shift M) (Syn.shift k)) (Syn.shift o) := by
    simpa only [Δ, Fm.shift, Syn.shift, subst_squarePrincipal, subst_ap2] using h.shift.wk
  have rows : Δ ⊢[PRAAx] (inst2 positiveBody (rem (succ i) S) T ≐ inst2 positiveBody (rem (succ i) R) T) ⋏
      (inst2 negativeBody (rem (succ i) S) T ≐ inst2 negativeBody (rem (succ i) R) T) := by
    simpa only [T,t,P,Q,S,R,Syn.shift,subst_pairT,subst_ap2,PTm.subst_mul] using
      signed_rows (Syn.shift M) (Syn.shift k) (Syn.shift o) (succ i) hhM hh4 hhk hho hhs
  have row (χ : PTm 2) (e : Δ ⊢[PRAAx] inst2 χ (rem (succ i) S) T ≐ inst2 χ (rem (succ i) R) T) :
      Δ ⊢[PRAAx] inst2 (reciprocalCharacterBody χ) i (Syn.shift A) ≐
        inst2 (reciprocalCharacterBody χ) i (Syn.shift B) := by
    have atP := (reciprocal_character_at (Γ := Δ) χ i y (pairT S T)).eqTrans
      (congrMul (perB_at χ (succ i) S T) (.eqRefl _))
    have atQ := (reciprocal_character_at (Γ := Δ) χ i y (pairT R T)).eqTrans
      (congrMul (perB_at χ (succ i) R T) (.eqRefl _))
    simpa only [A,B,y,S,R,T,Syn.shift,subst_pairT] using atP.eqTrans ((congrMul e (.eqRefl _)).eqTrans atQ.eqSymm)
  exact .andI (sum_congr_bounded _ _ A B Y (.allI (.impI (row _ rows.andE₁))))
    (sum_congr_bounded _ _ A B Y (.allI (.impI (row _ rows.andE₂))))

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
