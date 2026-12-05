import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.FourResiduePrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.TwoResidueCharacterRows
import IPRADerivations.Foundations.NumeralPrimes

/-! Certify a literal weighted period with four supported rows from the
divisors of its omitted slots. Instantiations cover moduli 5, 8, 10 and 12. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourUnitCharacterPeriods
open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul qadd_canonical)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianReciprocalHorner (qadd_zero_right)
open GaussianRationalFiniteSum (sum sum_index_congr sum_canonical)
open GaussianRationalSumAlgebra (qadd_associative)
open ChangedLevelPrimePrefix (prefixData)
open CorrectedCharacterWeightedTail (body)
open ChangedLevelCharacterSamples (sample)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianCoefficientNameBounds (unit)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private def terms (h y : ℕ) (head a b c d : PTm n) : ℕ → PTm n
  | 0 => head
  | i+1 =>
    let previous := terms h y head a b c d i
    if i+1 = 1 then qadd previous a
    else if i+1 = 1+h then qadd previous b
    else if i+1 = y then qadd previous c
    else if i+1 = y+h then qadd previous d
    else previous

private theorem num_addition (r s : ℕ) : Γ ⊢[PRAAx] num r+num s ≐ (num (r+s) : PTm n) := by
  apply deriveNat
  ipra_simps
  push_cast
  ring

private theorem factor {b d k : ℕ} (e : b=d*k) : Γ ⊢[PRAAx] (num b : PTm n) ≐ num d*num k := by
  rw [e]
  exact (Foundations.NumeralPrimes.num_mul d k).eqSymm

private theorem multiple (N d k : PTm n) (hd : Γ ⊢[PRAAx] le one d) (e : Γ ⊢[PRAAx] N ≐ d*k) :
    Γ ⊢[PRAAx] dvd d N :=
  (div_mod_unique_at (Common.pos_of_one_le hd) (e.eqTrans (add_zero _).eqSymm) hd).andE₂

private theorem block (q h y : ℕ) (large : 2≤q)
    (miss : ∀ i : Fin q, i.val+1 ≠ 1 → i.val+1 ≠ 1+h → i.val+1 ≠ y → i.val+1 ≠ y+h →
      2≤Nat.gcd (i.val+1) q)
    (fitB : 1+h < q) (fitC : y < q) (fitD : y+h < q)
    (layout : ∀ {n : ℕ} (head a b c d : PTm n), terms h y head a b c d q =
      qadd (qadd (qadd (qadd head a) b) c) d) : FourResiduePrefix.periodLaw q h y := by
  intro n Δ M o c K p a b tp tn den ho hd real
  let Q : PTm n := num q
  let H : PTm n := num h
  let Y : PTm n := num y
  let B := M*Q
  let x := prefixData Q o c K p a b tp tn den
  let S (j : ℕ) := sum body (B+num j) x
  let head := sum body B x
  let R (v : PTm n) := radiusPoint (rootWeight K a b (B+v)) (unit K)
  let Z (v : PTm n) := qmul (sample Q o c v) (R v)
  let F (j : ℕ) := terms h y head (R one) (Z (one+H)) (Z Y) (Z (Y+H)) j
  have hq : Δ ⊢[PRAAx] le two Q := Foundations.NumeralPrimes.num_le large
  have pos := le_trans Common.one_le_two hq
  have here (k : ℕ) : Δ ⊢[PRAAx] succ (B+num k) ≐ B+num (k+1) := by
    change Δ ⊢[PRAAx] succ (B+num k) ≐ B+succ (num k)
    ipra_ring
  have next (k : ℕ) : Δ ⊢[PRAAx] S (k+1) ≐ qadd (S k) (inst2 body (B+num k) x) :=
    (sum_index_congr body (here k).eqSymm (.eqRefl x)).eqTrans (GaussianRationalFiniteSum.sum_succ body _ _)
  have unitRow (k : ℕ) (v : PTm n) (fit : Δ ⊢[PRAAx] lt v Q) (e : Δ ⊢[PRAAx] num (k+1) ≐ v) :=
    TwoResidueCharacterRows.second Q v o c K p a b tp tn den M (B+num k) pos fit hd real
      ((here k).eqTrans (congrAdd (.eqRefl B) e))
  have numeral {k l : ℕ} (e : k=l) : Δ ⊢[PRAAx] (num k : PTm n) ≐ num l := by rw [e]; exact .eqRefl _
  have all (k : ℕ) (hk : k≤q) : Δ ⊢[PRAAx] S k ≐ F k := by
    induction k with
    | zero => exact sum_index_congr body (add_zero B) (.eqRefl x)
    | succ k ih =>
      have prev := ih (by omega)
      by_cases ea : k+1=1
      · have r := TwoResidueCharacterRows.identity Q o c K p a b tp tn den M (B+num k) hq ho hd real
          ((here k).eqTrans (congrAdd (.eqRefl B) (numeral ea)))
        simpa only [F,terms,if_pos ea] using (next k).eqTrans (qadd_congr prev r)
      by_cases eb : k+1=1+h
      · have e := (numeral eb).eqTrans (num_addition 1 h).eqSymm
        have r := unitRow k (one+H) (lt_congr (num_addition 1 h).eqSymm (.eqRefl Q) (Foundations.NumeralPrimes.num_lt fitB)) e
        simpa only [F,terms,if_neg ea,if_pos eb] using (next k).eqTrans (qadd_congr prev r)
      by_cases ec : k+1=y
      · have r := unitRow k Y (Foundations.NumeralPrimes.num_lt fitC) (numeral ec)
        simpa only [F,terms,if_neg ea,if_neg eb,if_pos ec] using (next k).eqTrans (qadd_congr prev r)
      by_cases ed : k+1=y+h
      · have e := (numeral ed).eqTrans (num_addition y h).eqSymm
        have r := unitRow k (Y+H) (lt_congr (num_addition y h).eqSymm (.eqRefl Q) (Foundations.NumeralPrimes.num_lt fitD)) e
        simpa only [F,terms,if_neg ea,if_neg eb,if_neg ec,if_pos ed] using (next k).eqTrans (qadd_congr prev r)
      let d := Nat.gcd (k+1) q
      have hd2 : Δ ⊢[PRAAx] le two (num d) := Foundations.NumeralPrimes.num_le (miss ⟨k,by omega⟩ ea eb ec ed)
      have hp := le_trans Common.one_le_two hd2
      obtain ⟨cq,eq⟩ := Nat.gcd_dvd_right (k+1) q
      obtain ⟨cr,er⟩ := Nat.gcd_dvd_left (k+1) q
      have Qeq : Δ ⊢[PRAAx] Q ≐ num d*num cq := factor eq
      have Neq : Δ ⊢[PRAAx] succ (B+num k) ≐ num d*(M*num cq+num cr) :=
        (here k).eqTrans ((congrAdd (congrMul (.eqRefl M) Qeq) (factor er)).eqTrans (by ipra_ring))
      have r := TwoResidueCharacterRows.zero_of_factor Q (num d) o c K p a b tp tn den (B+num k) pos hd2 ho
        (multiple _ _ _ hp Qeq) (multiple _ _ _ hp Neq)
      have same := (next k).eqTrans ((qadd_congr (.eqRefl _) r).eqTrans ((qadd_zero_right _ (sum_canonical _ _ _)).eqTrans prev))
      simpa only [F,terms,if_neg ea,if_neg eb,if_neg ec,if_neg ed] using same
  have full := all q (Nat.le_refl _)
  change Δ ⊢[PRAAx] S q ≐ terms h y head (R one) (Z (one+H)) (Z Y) (Z (Y+H)) q at full
  rw [layout] at full
  have pair := qadd_associative (Γ := Δ) head (R one) (Z (one+H))
  have triple := (qadd_congr pair (.eqRefl (Z Y))).eqTrans (qadd_associative _ _ _)
  have four := (qadd_congr triple (.eqRefl (Z (Y+H)))).eqTrans (qadd_associative _ _ _)
  exact (sum_index_congr body (m := succ M*Q) (l := B+num q) (by dsimp only [B,Q]; ipra_ring) (.eqRefl x)).eqTrans (full.eqTrans four)

theorem five : FourResiduePrefix.periodLaw 5 1 3 := block 5 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by intros; rfl)
theorem eight : FourResiduePrefix.periodLaw 8 2 5 := block 8 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by intros; rfl)
theorem ten : FourResiduePrefix.periodLaw 10 2 7 := block 10 2 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by intros; rfl)
theorem twelve : FourResiduePrefix.periodLaw 12 4 7 := block 12 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by intros; rfl)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourUnitCharacterPeriods
