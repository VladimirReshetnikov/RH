import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowSquareStep
import IPRADerivations.Core.BinderTactics
import IPRADerivations.DiophantineNumberTheory.ModularCertificate

/-! A bounded lift for the polynomial (c+c^2-U) at powers of a conductor. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowPolynomialLift

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul' dvd_of_eq' dvd_sub' eq_of_dvd')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def next (P U c : PTm n) : PTm n := rem (monus (P+U) (rem (c*c) P)) P

ipra_subst next [subst_ap2, PTm.subst_monus, PTm.subst_add, PTm.subst_mul]

private def step : PTm 3 := next (fstT (var 2)) (sndT (var 2)) (var 1)

/-- Repeat (c mapsto U-c^2 pmod{P}) from zero. -/
def iterate (P U j : PTm n) : PTm n := ap2 (rec2 zero step) j (pairT P U)

ipra_subst iterate [subst_ap2, subst_pairT]

private theorem iterate_zero (P U : PTm n) : Γ ⊢[PRAAx] iterate P U zero ≐ zero := by
  simpa only [iterate, PTm.subst_zero] using (rec2_zero (Γ := Γ) zero step (pairT P U))

private theorem iterate_succ (P U j : PTm n) :
    Γ ⊢[PRAAx] iterate P U (succ j) ≐ next P U (iterate P U j) := by
  have he : Γ ⊢[PRAAx] iterate P U (succ j) ≐ next (fstT (pairT P U)) (sndT (pairT P U)) (iterate P U j) := by
    simpa only [step, subst_next, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, iterate] using (rec2_succ (Γ := Γ) zero step j (pairT P U))
  exact he.eqTrans (congrAp2 remF
    (congrMonus (congrAdd (fst_pair P U) (snd_pair P U))
      (congrAp2 remF (.eqRefl _) (fst_pair P U))) (fst_pair P U))

private theorem next_balance (P U c : PTm n) (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) :
    Γ ⊢[PRAAx] rem (next P U c+c*c) P ≐ rem U P := by
  let r := rem (c*c) P
  let d := monus (P+U) r
  have hr : Γ ⊢[PRAAx] le r (P+U) :=
    le_trans (le_of_lt (div_mod_at (x := c*c) hP).andE₂) (le_add_right P U)
  have balance : Γ ⊢[PRAAx] d+r ≐ U+P*one := by
    ipra_lc -(natEq (eq_add_of_le hr))
  have reduced : Γ ⊢[PRAAx] rem (next P U c+c*c) P ≐ rem (d+r) P :=
    rem_add_congr hP (Division.rem_idempotent (x := d) hP) (Division.rem_idempotent (x := c*c) hP).eqSymm
  exact reduced.eqTrans ((congrAp2 remF balance (.eqRefl _)).eqTrans
    (Division.div_mod_add_mul hP).andE₂)

private theorem reduce_congruence {P R x y : PTm n}
    (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) (hR : Γ ⊢[PRAAx] R ≐ succ (pred R))
    (factor : Γ ⊢[PRAAx] dvd R P) (he : Γ ⊢[PRAAx] rem x P ≐ rem y P) :
    Γ ⊢[PRAAx] rem x R ≐ rem y R := by
  have h := eq_of_dvd' hR factor
  exact (Division.rem_rem_of_mul (x := x) hR hP h).eqSymm.eqTrans
    ((congrAp2 remF he (.eqRefl _)).eqTrans (Division.rem_rem_of_mul (x := y) hR hP h))

private theorem power_positive (M j : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] pw M j ≐ succ (pred (pw M j)) :=
  Common.pos_of_one_le (pw_one_le hM j)

private theorem power_divides (M j k : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (order : Γ ⊢[PRAAx] le j k) : Γ ⊢[PRAAx] dvd (pw M j) (pw M k) :=
  dvd_of_eq' (power_positive M j hM)
    ((congrAp2 powF (eq_add_of_le order) (.eqRefl M)).eqTrans (pw_add _ _ _))

private def invariant (M U j c : PTm n) : Fm PTm n :=
  dvd M c ⋏ (rem (c+c*c) (pw M j) ≐ rem U (pw M j))

ipra_subst invariant [dvd, Fm.subst_and, Fm.subst_eq, subst_ap2, PTm.subst_add, PTm.subst_mul, PTm.subst_zero]

private theorem invariant_congr (M U j : PTm n) {c d : PTm n} (he : Γ ⊢[PRAAx] c ≐ d)
    (h : Γ ⊢[PRAAx] invariant M U j c) : Γ ⊢[PRAAx] invariant M U j d := by
  ipra_eqSubst (invariant (Syn.shift M) (Syn.shift U) (Syn.shift j) (var 0)) using he, h [subst_invariant]

private theorem invariant_zero (M U : PTm n) : Γ ⊢[PRAAx] invariant M U zero zero := by
  let x := zero+(zero : PTm n)*zero
  have remOne (y : PTm n) : Γ ⊢[PRAAx] rem y one ≐ zero :=
    dvd_of_eq' (Common.succ_pos zero) ((one_mul y).eqSymm)
  have reduce (y : PTm n) : Γ ⊢[PRAAx] rem y (pw M zero) ≐ zero :=
    (congrAp2 remF (.eqRefl y) (pw_zero M)).eqTrans (remOne y)
  exact .andI (rem_zero M) ((reduce x).eqTrans (reduce U).eqSymm)

private theorem invariant_next (M U j k c : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hU : Γ ⊢[PRAAx] dvd M U) (hk : Γ ⊢[PRAAx] le one k)
    (hj : Γ ⊢[PRAAx] lt j k) (old : Γ ⊢[PRAAx] invariant M U j c) :
    Γ ⊢[PRAAx] invariant M U (succ j) (next (pw M k) U c) := by
  let P := pw M k
  let d := next P U c
  let R := pw M j
  let S := pw M (succ j)
  have hMpos := Common.pos_of_one_le hM
  have hP := power_positive M k hM
  have hR := power_positive M j hM
  have hS := power_positive M (succ j) hM
  have hb := next_balance P U c hP
  have factor : Γ ⊢[PRAAx] dvd M P := dvd_congr_left (pw_one M) (power_divides M one k hM hk)
  have valid : Γ ⊢[PRAAx] dvd M d := dvd_sub' hMpos
    ((reduce_congruence hP hMpos factor hb).eqTrans hU)
    (dvd_mul' hMpos c old.andE₁)
  have reduced := reduce_congruence hP hR (power_divides M j k hM (le_of_lt hj)) hb
  have eq : Γ ⊢[PRAAx] rem d R ≐ rem c R :=
    rem_of_balanced_add hR (.eqRefl (d+c*c)) (.eqRefl (c+c*c)) (.eqRefl _) (reduced.eqTrans old.andE₂.eqSymm)
  have increased : Γ ⊢[PRAAx] rem (d*d) S ≐ rem (c*c) S :=
    PrimeWindowSquareStep.square_at_next_power M j d c hM valid old.andE₁ eq
  exact .andI valid ((rem_add_congr hS (.eqRefl (rem d S)) increased).eqTrans
    (reduce_congruence hP hS (power_divides M (succ j) k hM hj) hb))

/-- Lift (c+c^2=U) modulo (M^k) in exactly (k) steps.
The witness remains divisible by (M). -/
theorem lift (M U k : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hU : Γ ⊢[PRAAx] dvd M U) (hk : Γ ⊢[PRAAx] le one k) :
    let c := iterate (pw M k) U k
    Γ ⊢[PRAAx] dvd M c ⋏ (rem (c+c*c) (pw M k) ≐ rem U (pw M k)) := by
  let P := pw M k
  let I : Fm PTm (n+1) := invariant (Syn.shift M) (Syn.shift U) (var 0)
    (iterate (Syn.shift P) (Syn.shift U) (var 0))
  have hQF : I.QF := ⟨trivial, trivial⟩
  have final : Γ ⊢[PRAAx] invariant M U k (iterate P U k) := by
    ipra_qfind_upto k with I (hQF) [I, subst_invariant, subst_iterate]
    · exact invariant_congr M U zero (iterate_zero P U).eqSymm (invariant_zero M U)
    · ipra_step [old, hj] with [hM, hU, hk] using [I, P, subst_invariant, subst_iterate, dvd, subst_ap2]
      exact invariant_congr _ _ _ (iterate_succ _ _ _).eqSymm (invariant_next _ _ _ _ _ hM hU hk hj old)
  exact final

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowPolynomialLift
