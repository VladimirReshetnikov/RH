import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CoprimeStagesProducts

/-!
# `X^g − 1` divides the divisor product `P_d` for a proper divisor `g` of `d`

Notation as in `CoprimeStagesProducts`: `Φ_e = phi e`, `gauss a j = ∏_{1 ≤ e < j, e ∣ a} Φ_e`
(Gaussian lists), `[A](z)` the value at `z`, `P_d` the computed divisor product (`divisorMonic (d−1)`).
`split a b j` is the Gaussian product `∏_{1 ≤ e < j, e ∣ a, e ∤ b} Φ_e`.

Proved, for arbitrary terms:

* `split_law`: if `b ≥ 1` and `b ∣ a`, then `[gauss a j](z) = [gauss b j](z)·[split a b j](z)` at
  every point, for every `j` (induction on `j`; a divisor of `b` divides `a`);
* `gauss_constant`: for `b ≥ 1` and `j ≥ b+1`, `gauss b j = gauss b (b+1)` (no divisor of `b`
  exceeds `b`);
* `divisor_binomial`: **if every division at `m' < d` is exact, `1 ≤ g < d` and `g ∣ d`, then
  `P_d = (X^g − 1)·split d g d` at every point** (`P_d = gauss d d`, the split, and
  `gauss g (g+1) = P_g·Φ_g = X^g − 1` by exactness at `g`).

Nothing is assumed beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CoprimeStagesSplit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalSyntheticDivision (qone qmul_congr qone_canonical)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open CyclotomicExactDivides (cyclotomicExact divisorMonic)
open CoprimeStagesLists (mul unit mul_value unit_value subst_mul subst_unit)
open CoprimeStagesProducts (phi gauss gauss_zero gauss_skip gauss_take gauss_keep subst_phi subst_gauss
  divisor_value binomial_split exact_mono)

local notation "binomial" => GaussianRationalPowerMinusOne.polynomial

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The split product -/

/-- Multiply by `Φ_e` when `1 ≤ e`, `e ∣ a` and `e ∤ b`. -/
def splitStep (a b e A : PTm n) : PTm n :=
  RationalArithmetic.select (Signum.sg e) A
    (RationalArithmetic.select (Signum.sg (rem a e))
      (RationalArithmetic.select (Signum.sg (rem b e)) A (mul A (phi e))) A)

ipra_subst splitStep [Signum.sg]

def splitStepF : PR 4 := PTm.toPR (splitStep (var 0) (var 1) (var 2) (var 3))
def splitInitial : PTm 1 := unit
def splitBody : PTm 3 := app splitStepF ![fstT (var 2), sndT (var 2), var 0, var 1]
def splitF : PR 2 := rec2 splitInitial splitBody

/-- `∏_{1 ≤ e < j, e ∣ a, e ∤ b} Φ_e`. -/
def split (a b j : PTm n) : PTm n := ap2 splitF j (pairT a b)

ipra_subst split

theorem split_zero (a b : PTm n) : Γ ⊢[PRAAx] split a b zero ≐ unit := by
  have e := rec2_zero (Γ := Γ) splitInitial splitBody (pairT a b)
  simp only [splitInitial, subst_unit] at e
  exact e

theorem step_program (a b e A : PTm n) : Γ ⊢[PRAAx] app splitStepF ![a, b, e, A] ≐ splitStep a b e A := by
  simpa [splitStepF] using toPR_eq (Γ := Γ) (splitStep (var 0) (var 1) (var 2) (var 3) : PTm 4) ![a, b, e, A]

theorem split_succ (a b j : PTm n) : Γ ⊢[PRAAx] split a b (succ j) ≐ splitStep a b j (split a b j) := by
  have e : Γ ⊢[PRAAx] split a b (succ j) ≐
      app splitStepF ![fstT (pairT a b), sndT (pairT a b), j, split a b j] :=
    rec2_succ_app splitInitial splitStepF ![fstT (var 2), sndT (var 2), var 0, var 1] j (pairT a b) _
      (by funext i; fin_cases i <;> simp; rfl)
  refine e.eqTrans ((step_program _ _ _ _).eqTrans ?_)
  ipra_congr (splitStep (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair a b, snd_pair a b, Prf.eqRefl j, Prf.eqRefl (split a b j)]

theorem sg_one_of {x : PTm n} (h : Γ ⊢[PRAAx] x ≐ succ (pred x)) : Γ ⊢[PRAAx] Signum.sg x ≐ one :=
  (Common.congrSg h).eqTrans (Signum.sg_succ _)

theorem sg_zero_of {x : PTm n} (h : Γ ⊢[PRAAx] x ≐ zero) : Γ ⊢[PRAAx] Signum.sg x ≐ zero :=
  (Common.congrSg h).eqTrans Signum.sg_zero

/-! ### The split law -/

/-- A divisor of `b` divides `a` when `b ∣ a`. -/
theorem rem_trans {a b j : PTm n} (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hj : Γ ⊢[PRAAx] j ≐ succ (pred j))
    (hab : Γ ⊢[PRAAx] rem a b ≐ zero) (hbj : Γ ⊢[PRAAx] rem b j ≐ zero) : Γ ⊢[PRAAx] rem a j ≐ zero := by
  have h1 : Γ ⊢[PRAAx] dvd (succ (pred b)) a := (congrAp2 remF (.eqRefl a) hb.eqSymm).eqTrans hab
  have h2 : Γ ⊢[PRAAx] dvd (succ (pred j)) (succ (pred b)) :=
    (congrAp2 remF hb.eqSymm hj.eqSymm).eqTrans hbj
  have h3 : Γ ⊢[PRAAx] dvd (succ (pred j)) a := dvd_congr (eq_of_dvd h1).eqSymm (dvd_mul _ h2)
  exact (congrAp2 remF (.eqRefl a) hj).eqTrans h3

def splitLaw (a b z j : PTm n) : Fm PTm n :=
  evaluate (gauss a j) z ≐ qmul (evaluate (gauss b j) z) (evaluate (split a b j) z)

ipra_subst splitLaw

theorem split_base (a b z : PTm n) : Γ ⊢[PRAAx] splitLaw a b z zero := by
  unfold splitLaw
  have u : ∀ c : PTm n, Γ ⊢[PRAAx] evaluate (gauss c zero) z ≐ qone := fun c =>
    (evaluate_congr (gauss_zero c) (.eqRefl z)).eqTrans (unit_value z)
  have s0 : Γ ⊢[PRAAx] evaluate (split a b zero) z ≐ qone :=
    (evaluate_congr (split_zero a b) (.eqRefl z)).eqTrans (unit_value z)
  ipra_gauss_eq with [u a, u b, s0]

theorem split_step (a b z j : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hab : Γ ⊢[PRAAx] rem a b ≐ zero)
    (ih : Γ ⊢[PRAAx] splitLaw a b z j) : Γ ⊢[PRAAx] splitLaw a b z (succ j) := by
  unfold splitLaw at ih ⊢
  ipra_cases zero_or_succ j as [hj, hjs] with [hb, hab, ih]
  · have kW := (split_succ a b j).eqTrans (RationalArithmetic.select_zero _ _ _ (sg_zero_of hj))
    exact (evaluate_congr (gauss_skip a j hj) (.eqRefl z)).eqTrans (ih.eqTrans
      (qmul_congr (evaluate_congr (gauss_skip b j hj) (.eqRefl z)).eqSymm
        (evaluate_congr kW (.eqRefl z)).eqSymm))
  · ipra_cases zero_or_succ (rem b j) as [hbj, hbj] with [hb, hab, ih, hjs]
    · -- `j ∣ b`: both products move, the split does not
      have haj := rem_trans hb hjs hab hbj
      have kW := (split_succ a b j).eqTrans ((RationalArithmetic.select_one _ _ _ (sg_one_of hjs)).eqTrans
        ((RationalArithmetic.select_zero _ _ _ (sg_zero_of haj)).eqTrans
          (RationalArithmetic.select_zero _ _ _ (sg_zero_of hbj))))
      have va := (evaluate_congr (gauss_take a j hjs haj) (.eqRefl z)).eqTrans (mul_value _ _ z)
      have vb := (evaluate_congr (gauss_take b j hjs hbj) (.eqRefl z)).eqTrans (mul_value _ _ z)
      refine va.eqTrans ((qmul_congr ih (.eqRefl _)).eqTrans (Prf.eqTrans ?_
        (qmul_congr vb.eqSymm (evaluate_congr kW (.eqRefl z)).eqSymm)))
      ipra_gauss_eq
    · have kb := gauss_keep b j hjs hbj
      ipra_cases zero_or_succ (rem a j) as [haj, haj] with [ih, hjs, hbj, kb]
      · -- `j ∣ a`, `j ∤ b`: the split moves
        have tW := (split_succ a b j).eqTrans ((RationalArithmetic.select_one _ _ _ (sg_one_of hjs)).eqTrans
          ((RationalArithmetic.select_zero _ _ _ (sg_zero_of haj)).eqTrans
            (RationalArithmetic.select_one _ _ _ (sg_one_of hbj))))
        have va := (evaluate_congr (gauss_take a j hjs haj) (.eqRefl z)).eqTrans (mul_value _ _ z)
        exact va.eqTrans ((qmul_congr ih (.eqRefl _)).eqTrans ((qmul_associative _ _ _).eqTrans
          (qmul_congr (evaluate_congr kb (.eqRefl z)).eqSymm
            ((mul_value _ _ z).eqSymm.eqTrans (evaluate_congr tW.eqSymm (.eqRefl z))))))
      · have kW := (split_succ a b j).eqTrans ((RationalArithmetic.select_one _ _ _ (sg_one_of hjs)).eqTrans
          (RationalArithmetic.select_one _ _ _ (sg_one_of haj)))
        exact (evaluate_congr (gauss_keep a j hjs haj) (.eqRefl z)).eqTrans (ih.eqTrans
          (qmul_congr (evaluate_congr kb (.eqRefl z)).eqSymm (evaluate_congr kW (.eqRefl z)).eqSymm))

/-- **The split law.** -/
theorem split_law (a b z j : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hab : Γ ⊢[PRAAx] rem a b ≐ zero) :
    Γ ⊢[PRAAx] splitLaw a b z j := by
  ipra_induct j (trivial) using [subst_splitLaw]
  · exact split_base a b z
  · ipra_step [ih] with [hb, hab] using [ConciseIPRA.PTm.subst_succ, PTm.subst_pred, subst_ap2,
      ConciseIPRA.PTm.subst_zero]
    exact split_step (Syn.shift a) (Syn.shift b) (Syn.shift z) (var 0) hb hab ih

/-! ### No divisor of `b` above `b` -/

def constantLaw (b j : PTm n) : Fm PTm n := le (succ b) j ⟶ gauss b j ≐ gauss b (succ b)

ipra_subst constantLaw

theorem constant_step (b j : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (ih : Γ ⊢[PRAAx] constantLaw b j) :
    Γ ⊢[PRAAx] constantLaw b (succ j) := by
  unfold constantLaw
  ipra_enter [hle] with [hb, ih]
  have hbj := (succ_monus_succ _ _).eqSymm.eqTrans hle
  ipra_cases lt_or_le b j as [hlt, hge] with [hb, ih, hbj]
  · have hjpos := Common.pos_of_one_le (le_trans (Common.succ_le_succ (zero_le b)) hlt)
    have hr := (Division.div_mod_of_lt hjpos hlt).andE₂
    have hrs := hr.eqTrans (hb.eqTrans (congrSucc (congrPred hr).eqSymm))
    exact (gauss_keep b j hjpos hrs).eqTrans (Prf.impE ih hlt)
  · ipra_congr (gauss (var 0) (succ (var 1)) : PTm 2) with [Prf.eqRefl b, le_antisymm hge hbj]

/-- **No divisor of `b` above `b`**: `gauss b j = gauss b (b+1)` for `j ≥ b+1`. -/
theorem gauss_constant (b j : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hj : Γ ⊢[PRAAx] le (succ b) j) :
    Γ ⊢[PRAAx] gauss b j ≐ gauss b (succ b) := by
  refine Prf.impE ?_ hj
  ipra_induct j (⟨le_QF _ _, trivial⟩) using [subst_constantLaw]
  · exact .impI (lt_zero_absurd _ Prf.hyp0)
  · ipra_step [ih] with [hb] using [ConciseIPRA.PTm.subst_succ, PTm.subst_pred]
    exact constant_step (Syn.shift b) (var 0) hb ih

/-! ### `P_d = (X^g − 1) · split d g d` -/

/-- **`X^g − 1` divides `P_d`**, with the explicit cofactor `split d g d`. Here `d = D+1`, `g = G+1`. -/
theorem divisor_binomial (D G z : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact D)
    (hlt : Γ ⊢[PRAAx] lt (succ G) (succ D)) (hdiv : Γ ⊢[PRAAx] rem (succ D) (succ G) ≐ zero) :
    Γ ⊢[PRAAx] evaluate (divisorMonic D) z ≐
      qmul (evaluate (binomial (succ G)) z) (evaluate (split (succ D) (succ G) (succ D)) z) := by
  let d := succ D
  let g := succ G
  have hg : Γ ⊢[PRAAx] g ≐ succ (pred g) := congrSucc (pred_succ G).eqSymm
  have pd := divisor_value D z hExact
  have sp : Γ ⊢[PRAAx] splitLaw d g z d := split_law d g z d hg hdiv
  unfold splitLaw at sp
  have cst : Γ ⊢[PRAAx] gauss g d ≐ gauss g (succ g) := gauss_constant g d hg hlt
  have tk : Γ ⊢[PRAAx] gauss g (succ g) ≐ mul (gauss g g) (phi g) := gauss_take g g hg (dvd_self G)
  have hGD : Γ ⊢[PRAAx] le (succ G) D := (succ_monus_succ _ _).eqSymm.eqTrans hlt
  have bs := binomial_split G z (exact_mono D (succ G) hExact hGD)
  have vg : Γ ⊢[PRAAx] evaluate (gauss g d) z ≐ evaluate (binomial g) z :=
    (evaluate_congr (cst.eqTrans tk) (.eqRefl z)).eqTrans ((mul_value _ _ z).eqTrans
      ((qmul_commutative _ _).eqTrans bs.eqSymm))
  exact pd.eqTrans (sp.eqTrans (qmul_congr vg (.eqRefl _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CoprimeStagesSplit
