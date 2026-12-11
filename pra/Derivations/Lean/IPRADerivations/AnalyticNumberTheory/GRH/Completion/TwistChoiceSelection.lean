import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistChoiceCount
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.PrimeTest
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.SumOrder
import IPRADerivations.Foundations.BooleanBits

/-!
# Selecting an unmarked quadratic twist in a bounded search

A candidate is a prime in the prescribed residue class, congruent to 7 modulo 8
and coprime to the base modulus. A detector program returns zero when it does
not mark a candidate. The candidate, marked and unmarked indicators all read
the same packed parameter: the modulus, the residue and the detector data.

If the candidate count exceeds the marked count, the library's bounded search
returns the first unmarked candidate. At the schedule of `TwistChoiceCount`,
the two analytic counting inequalities suffice. The prime-count inequality,
the marked-count inequality and the implication from zero detector output to
a table certificate remain separate inputs.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistChoiceSelection

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations.BooleanBits (Bit band_bit left_of_band right_of_band)
open LeanProofs.IPRA.Foundations.BoundedFormulas (and_both)
open LeanProofs.IPRA.Foundations.BoundedReflection (ex_cases ex_intro ex_elim ex_least ex_none wit)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Common (eq_of_eqb eqb_compl_add eqb_zero_or_one)
open TwistChoiceCount (meanConst primeBound schedule_gap two_pow_positive width widthExponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Store the modulus, residue class and additional data read by the detector. -/
abbrev parameters (q a data : PTm n) : PTm n := pairT q (pairT a data)

/-- A candidate is prime, in the prescribed class and in the required
quadratic-reciprocity class. Its coprimality is recorded for the table consumer. -/
def candidateBit (d x : PTm n) : PTm n :=
  eqb (ap1 primeCode d) one *
    (eqb (rem d (fstT x)) (fstT (sndT x)) *
      (eqb (rem d (num 8)) (num 7) * eqb (gcd (fstT x) d) one))

private theorem subst_candidate_gcd {m : ℕ} (σ : Fin n → PTm m) (a b : PTm n) :
    Syn.subst σ (gcd a b) = gcd (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [gcd, subst_ex2, PTm.subst_succ]

@[simp] theorem subst_candidateBit {m : ℕ} (σ : Fin n → PTm m) (d x : PTm n) :
    Syn.subst σ (candidateBit d x) = candidateBit (Syn.subst σ d) (Syn.subst σ x) := by
  simp only [candidateBit, PTm.subst_mul, subst_eqb, subst_candidate_gcd, subst_fstT, subst_sndT,
    subst_ap1, rem, subst_ap2, PTm.subst_succ, PTm.subst_zero, PTm.subst_num]

/-- The indicator with index `0` and packed parameter `1`. -/
abbrev candidateBody : PTm 2 := candidateBit (var 0) (var 1)

/-- Count a candidate as marked precisely when its detector output is nonzero. -/
abbrev markedBody (detector : PTm 2) : PTm 2 :=
  candidateBody * monus one (eqb detector zero)

/-- The detector leaves a candidate unmarked precisely when its output is zero. -/
abbrev unmarkedBody (detector : PTm 2) : PTm 2 :=
  candidateBody * eqb detector zero

theorem candidate_body_at (d x : PTm n) :
    inst2 candidateBody d x = candidateBit d x := by
  simp [inst2, subst_candidateBit]

theorem marked_body_at (detector : PTm 2) (d x : PTm n) :
    inst2 (markedBody detector) d x =
      candidateBit d x * monus one (eqb (inst2 detector d x) zero) := by
  simp [inst2, subst_candidateBit]

theorem unmarked_body_at (detector : PTm 2) (d x : PTm n) :
    inst2 (unmarkedBody detector) d x =
      candidateBit d x * eqb (inst2 detector d x) zero := by
  simp [inst2, subst_candidateBit]

/-- The number of candidates in `[0, D]`. -/
abbrev candidateCount (D x : PTm n) : PTm n := ap2 (sumF candidateBody) (succ D) x

/-- The number of marked candidates in `[0, D]`. -/
abbrev markedCount (detector : PTm 2) (D x : PTm n) : PTm n :=
  ap2 (sumF (markedBody detector)) (succ D) x

/-- The first unmarked candidate up to `D`, with sentinel `D + 1`. -/
abbrev chosen (detector : PTm 2) (D x : PTm n) : PTm n :=
  wit (unmarkedBody detector) (succ D) x

private theorem candidate_cases (d x : PTm n) : Γ ⊢[PRAAx] Bit (candidateBit d x) :=
  band_bit (eqb_zero_or_one _ _) (band_bit (eqb_zero_or_one _ _)
    (band_bit (eqb_zero_or_one _ _) (eqb_zero_or_one _ _)))

private theorem candidate_read (d q a data : PTm n) :
    Γ ⊢[PRAAx] candidateBit d (parameters q a data) ≐
      eqb (ap1 primeCode d) one * (eqb (rem d q) a *
        (eqb (rem d (num 8)) (num 7) * eqb (gcd q d) one)) := by
  let x := parameters q a data
  have hq : Γ ⊢[PRAAx] fstT x ≐ q := fst_pair q (pairT a data)
  have ha : Γ ⊢[PRAAx] fstT (sndT x) ≐ a :=
    (congrFst (snd_pair q (pairT a data))).eqTrans (fst_pair a data)
  have readGcd : Γ ⊢[PRAAx] gcd (fstT x) d ≐ gcd q d := by
    simpa only [inst2, subst_candidate_gcd, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] using congrInst2 (gcd (var 0) (var 1)) hq (.eqRefl d)
  exact congrMul (.eqRefl _) (congrMul (Common.congrEqb (congrAp2 remF (.eqRefl d) hq) ha)
    (congrMul (.eqRefl _) (Common.congrEqb readGcd (.eqRefl one))))

/-- The prime count depends only on the modulus and residue, so a supply
bound can be reused with any detector datum. -/
theorem candidate_count_data (D q a x y : PTm n) :
    Γ ⊢[PRAAx] candidateCount D (parameters q a x) ≐ candidateCount D (parameters q a y) := by
  ipra_sum_congr [_index] using [subst_pairT]
  rw [candidate_body_at, candidate_body_at]
  exact (candidate_read (var 0) (Syn.shift q) (Syn.shift a) (Syn.shift x)).eqTrans
    (candidate_read (var 0) (Syn.shift q) (Syn.shift a) (Syn.shift y)).eqSymm

/-- The selected bit supplies the primality, residue, parity and coprimality
guards of the quadratic twist. -/
theorem candidate_guards (d q a data : PTm n)
    (accepted : Γ ⊢[PRAAx] candidateBit d (parameters q a data) ≐ one) :
    Γ ⊢[PRAAx] Primes.prime d ⋏ ((rem d q ≐ a) ⋏ ((rem d (num 8) ≐ num 7) ⋏
      ((par d ≐ one) ⋏ (gcd q d ≐ one)))) := by
  have bits := (candidate_read d q a data).eqSymm.eqTrans accepted
  have hprime := LeanProofs.IPRA.AnalyticNumberTheory.GRH.prime_of_test
    (one_le_of_eq_one (eq_of_eqb (left_of_band (eqb_zero_or_one _ _) bits)))
  have classes := right_of_band (band_bit (eqb_zero_or_one _ _)
    (band_bit (eqb_zero_or_one _ _) (eqb_zero_or_one _ _))) bits
  have residue := eq_of_eqb (left_of_band (eqb_zero_or_one _ _) classes)
  have remaining := right_of_band (band_bit (eqb_zero_or_one _ _) (eqb_zero_or_one _ _)) classes
  have modEight := eq_of_eqb (left_of_band (eqb_zero_or_one _ _) remaining)
  have coprime := eq_of_eqb (right_of_band (eqb_zero_or_one _ _) remaining)
  have division := (div_mod_at (Γ := Γ) (x := d) (y := num 8) (c := num 7) (.eqRefl _)).andE₁
  have odd : Γ ⊢[PRAAx] d ≐ two*(num 4*quo d (num 8)+num 3)+one := by
    ipra_lc natEq division + natEq modEight
  exact .andI hprime (.andI residue (.andI modEight
    (.andI ((congrAp1 parF odd).eqTrans (par_double_succ _)) coprime)))

/-- Each prime with the required residues and coprimality contributes one
to the candidate count. -/
theorem candidate_bit_of_guards (d q a data : PTm n) (prime : Γ ⊢[PRAAx] Primes.prime d)
    (residue : Γ ⊢[PRAAx] rem d q ≐ a) (modEight : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (coprime : Γ ⊢[PRAAx] gcd q d ≐ one) :
    Γ ⊢[PRAAx] candidateBit d (parameters q a data) ≐ one :=
  (candidate_read d q a data).eqTrans (and_both
    (eqb_of_eq (LeanProofs.IPRA.AnalyticNumberTheory.GRH.test_of_prime prime))
    (and_both (eqb_of_eq residue) (and_both (eqb_of_eq modEight) (eqb_of_eq coprime))))

private theorem unmarked_cases (detector : PTm 2) (d x : PTm n) :
    Γ ⊢[PRAAx] Bit (inst2 (unmarkedBody detector) d x) := by
  rw [unmarked_body_at]
  exact band_bit (candidate_cases d x) (eqb_zero_or_one _ _)

/-- Each candidate is either marked or unmarked by the same detector. -/
theorem candidate_partition (detector : PTm 2) (d x : PTm n) :
    Γ ⊢[PRAAx] inst2 (markedBody detector) d x + inst2 (unmarkedBody detector) d x ≐
      inst2 candidateBody d x := by
  rw [marked_body_at, unmarked_body_at, candidate_body_at]
  exact ((mul_add _ _ _).eqSymm.eqTrans
    (congrMul (.eqRefl _) (eqb_compl_add (inst2 detector d x) zero))).eqTrans (by ipra_ring)

/-- A positive hit for the unmarked mask certifies the exact bounded selector. -/
theorem chosen_of_hit (test : PTm 2) (D x : PTm n)
    (hit : Γ ⊢[PRAAx] BoundedReflection.exB (unmarkedBody test) (succ D) x ≐ one) :
    let d := chosen test D x
    Γ ⊢[PRAAx] le d D ⋏ ((candidateBit d x ≐ one) ⋏ (inst2 test d x ≐ zero)) := by
  intro d
  have accepted := ex_elim (unmarkedBody test) hit
  have bit : Γ ⊢[PRAAx] inst2 (unmarkedBody test) d x ≐ one :=
    .orE (unmarked_cases test d x) (.botE _ (.impE accepted.andE₂.wk Prf.hyp0)) Prf.hyp0
  rw [unmarked_body_at] at bit
  exact .andI (Order.le_of_lt_succ accepted.andE₁)
    (.andI (left_of_band (candidate_cases d x) bit)
      (eq_of_eqb (right_of_band (eqb_zero_or_one _ _) bit)))

/-- A strict count gap produces an explicit prime candidate with zero detector
output. Every index smaller than the selected one has zero unmarked indicator. -/
theorem choose_of_count_gap (detector : PTm 2) (D x : PTm n)
    (gap : Γ ⊢[PRAAx] lt (markedCount detector D x) (candidateCount D x)) :
    let d := chosen detector D x
    Γ ⊢[PRAAx] le d D ⋏ ((candidateBit d x ≐ one) ⋏ (inst2 detector d x ≐ zero)) := by
  intro d
  let body := unmarkedBody detector
  have hit : Γ ⊢[PRAAx] BoundedReflection.exB body (succ D) x ≐ one := by
    refine .orE (ex_cases body (succ D) x) ?_ Prf.hyp0
    ipra_branch empty with [gap]
    have conflict := sum_le_params candidateBody (markedBody detector) x x (succ D) (by
      ipra_enter [hi] with [empty] using [BoundedReflection.exB, BoundedReflection.nB,
        BoundedReflection.allB, BoundedReflection.sgB]
      have unmarked := ex_none body empty hi
      exact le_congr
        ((candidate_partition detector (var 0) (Syn.shift x)).eqSymm.eqTrans
          ((congrAdd (.eqRefl _) unmarked).eqTrans (LeanProofs.IPRA.add_zero _))).eqSymm
        (.eqRefl _) (le_refl _))
    exact le_lt_absurd _ conflict gap
  exact chosen_of_hit detector D x hit

/-- Sum a nonnegative integer weight over the candidates up to `D`. -/
abbrev candidateMass (weight : PTm 2) (D x : PTm n) : PTm n :=
  ap2 (sumF (candidateBody*weight)) (succ D) x

/-- Sum the same weight over the marked candidates up to `D`. -/
abbrev markedMass (detector weight : PTm 2) (D x : PTm n) : PTm n :=
  ap2 (sumF (markedBody detector*weight)) (succ D) x

/-- A strict gap between bounded candidate and marked masses yields the
same first unmarked prime. The weight can be a rational weight cleared by
a single positive denominator. -/
theorem choose_of_mass_gap (detector weight : PTm 2) (D x : PTm n)
    (gap : Γ ⊢[PRAAx] lt (markedMass detector weight D x) (candidateMass weight D x)) :
    let d := chosen detector D x
    Γ ⊢[PRAAx] le d D ⋏ ((candidateBit d x ≐ one) ⋏ (inst2 detector d x ≐ zero)) := by
  let body := unmarkedBody detector
  refine chosen_of_hit detector D x (.orE (ex_cases body (succ D) x) ?_ Prf.hyp0)
  ipra_branch empty with [gap]
  have conflict := sum_le_params (candidateBody*weight) (markedBody detector*weight) x x (succ D)
    (by
      ipra_enter [hi] with [empty] using [BoundedReflection.exB, BoundedReflection.nB,
        BoundedReflection.allB, BoundedReflection.sgB]
      have unmarked := ex_none body empty hi
      have reduction := (candidate_partition (Γ := _) detector (var 0) (Syn.shift x)).eqSymm.eqTrans
        ((congrAdd (.eqRefl _) unmarked).eqTrans (LeanProofs.IPRA.add_zero _))
      simp only [inst2, PTm.subst_mul] at reduction ⊢
      exact le_congr (congrMul reduction.eqSymm (.eqRefl _)) (.eqRefl _) (le_refl _))
  exact le_lt_absurd _ conflict gap

/-- There is no unmarked candidate smaller than the selector. -/
theorem before_chosen (detector : PTm 2) (D x i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (chosen detector D x)) :
    Γ ⊢[PRAAx] inst2 (unmarkedBody detector) i x ≐ zero :=
  ex_least (unmarkedBody detector) hi

/-- The two counting inequalities of the twist schedule imply success of the
bounded search. The detector data can include the height and precision. -/
theorem choose_of_schedule (detector : PTm 2) (q a k h data : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (supply : Γ ⊢[PRAAx] le (primeBound q k h)
      (num 4*q*k*(q+widthExponent q k h)*candidateCount (primeBound q k h) (parameters q a data)))
    (marked : Γ ⊢[PRAAx] le (width q k h*markedCount detector (primeBound q k h) (parameters q a data))
      (num 3*q*meanConst k*primeBound q k h)) :
    let D := primeBound q k h
    let x := parameters q a data
    let d := chosen detector D x
    Γ ⊢[PRAAx] le d D ⋏ ((candidateBit d x ≐ one) ⋏ (inst2 detector d x ≐ zero)) := by
  intro D x d
  have hD : Γ ⊢[PRAAx] le one D :=
    Common.one_le_mul _ _ (pw_one_le hq _) (pw_one_le (two_pow_positive _) _)
  exact choose_of_count_gap detector D x (schedule_gap q k h D _ _ hD supply marked)

/-- Specialize a bounded detector-to-certificate implication to the
same selected prime. The certificate may quantify over all stored table rows. -/
theorem certificate_of_choice (detector : PTm 2) (D x : PTm n) (certificate : Fm PTm (n+1))
    (gap : Γ ⊢[PRAAx] lt (markedCount detector D x) (candidateCount D x))
    (bridge : Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift D) ⟶
      (candidateBit (var 0) (Syn.shift x) ≐ one) ⟶
      (inst2 detector (var 0) (Syn.shift x) ≐ zero) ⟶ certificate)) :
    Γ ⊢[PRAAx] certificate.subst (Syn.inst (chosen detector D x)) := by
  have witness := choose_of_count_gap detector D x gap
  ipra_elim bridge at (chosen detector D x)
    with [witness.andE₁, witness.andE₂.andE₁, witness.andE₂.andE₂]
    using [subst_candidateBit]

/-- The count argument proves that a separate table search succeeds. The returned prime is the
first candidate passing the table test, whose success is encoded by zero. -/
theorem first_passing_of_count_gap (detector failureTest : PTm 2) (D x : PTm n)
    (gap : Γ ⊢[PRAAx] lt (markedCount detector D x) (candidateCount D x))
    (bridge : Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift D) ⟶
      (candidateBit (var 0) (Syn.shift x) ≐ one) ⟶
      (inst2 detector (var 0) (Syn.shift x) ≐ zero) ⟶
      (inst2 failureTest (var 0) (Syn.shift x) ≐ zero))) :
    let d := chosen failureTest D x
    Γ ⊢[PRAAx] le d D ⋏ ((candidateBit d x ≐ one) ⋏ (inst2 failureTest d x ≐ zero)) := by
  let witness := chosen detector D x
  have hw := choose_of_count_gap detector D x gap
  have pass : Γ ⊢[PRAAx] inst2 failureTest witness x ≐ zero := by
    ipra_elim bridge at witness with [hw.andE₁, hw.andE₂.andE₁, hw.andE₂.andE₂]
      using [subst_candidateBit]
  have accepted : Γ ⊢[PRAAx] inst2 (unmarkedBody failureTest) witness x ≐ one := by
    rw [unmarked_body_at]
    exact and_both hw.andE₂.andE₁ (eqb_of_eq pass)
  have nonzero : Γ ⊢[PRAAx] neg (inst2 (unmarkedBody failureTest) witness x ≐ zero) :=
    .impI (BoundedReflection.one_ne_zero _ (accepted.wk.eqSymm.eqTrans Prf.hyp0))
  exact chosen_of_hit failureTest D x
    (ex_intro (unmarkedBody failureTest) nonzero (Order.lt_succ_of_le hw.andE₁))

#print axioms candidate_count_data
#print axioms candidate_guards
#print axioms candidate_bit_of_guards
#print axioms choose_of_count_gap
#print axioms choose_of_mass_gap
#print axioms before_chosen
#print axioms choose_of_schedule
#print axioms certificate_of_choice
#print axioms first_passing_of_count_gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistChoiceSelection
