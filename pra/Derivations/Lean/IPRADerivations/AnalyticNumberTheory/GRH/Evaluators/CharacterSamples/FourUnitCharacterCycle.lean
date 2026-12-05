import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.FiveCharacterCycle

/-! Read the original generated character cycle at composite moduli by folding
its actual table rows. A common divisor certificate drops each nonunit. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourUnitCharacterCycle
open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_pos num_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_one_of_coprime_dvd coprime_dvd_left gcd_comm_one)
open GeneratedExponentTables (count block)
open ChangedLevelCharacterSamples (sample subst_sample)
open NonprincipalExponentCoefficient (valueTable valueTable_entry valueRow subst_valueRow)
open RetainedCharacterCycle (cycleSum)
open GaussianRationalHorner (qzero qadd)
open GaussianRationalSyntheticDivision (qone qone_canonical qzero_canonical qadd_congr qzero_add)
open CharacterMeanZeroTable (rowBody row_body_at)
open FourResidueAxisMargin (cycle)
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read a row before the first wrap of the residue index. -/
theorem row_at (q o c r : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hr : Γ ⊢[PRAAx] lt r q) :
    let T := entry (block q) o
    Γ ⊢[PRAAx] inst2 rowBody r (valueTable (sndT T) q (fstT T) c) ≐ sample q o c r := by
  intro T
  let C := sndT T
  let h := fstT T
  have reduction := (div_mod_unique_at (q := zero) hq (by ipra_ring : Γ ⊢[PRAAx] r ≐ q*zero+r) hr).andE₂
  have e : Γ ⊢[PRAAx] valueRow C h c r ≐ valueRow C h c (rem r q) := by
    ipra_congr (valueRow (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl C,.eqRefl h,.eqRefl c,reduction.eqSymm] using [subst_valueRow]
  rw [row_body_at]
  exact (valueTable_entry C q h c r hr).eqTrans e

/-- A common numeral divisor greater than one excludes the identity gcd. -/
theorem nonunit {m i : ℕ} (hm : 1 ≤ m) (h : Nat.gcd i m ≠ 1) :
    Γ ⊢[PRAAx] neg (gcd (num i : PTm n) (num m) ≐ one) := by
  let d := Nat.gcd i m
  have pd : 0 < d := Nat.gcd_pos_of_pos_right i hm
  have big : 1 < d := by dsimp only [d] at *; omega
  have divs {a : ℕ} (da : d ∣ a) : Γ ⊢[PRAAx] dvd (num d : PTm n) (num a) := by
    obtain ⟨w,rfl⟩ := da
    exact dvd_of_eq' (num_pos pd) (num_mul d w).eqSymm
  have dp : Γ ⊢[PRAAx] (num d : PTm n) ≐ succ (pred (num d)) := num_pos pd
  have mp : Γ ⊢[PRAAx] (num m : PTm n) ≐ succ (pred (num m)) := num_pos hm
  refine .impI ?_
  have flip : (gcd (num i) (num m) ≐ one) :: Γ ⊢[PRAAx] gcd (num m) (num i) ≐ one := gcd_comm_one mp.wk Prf.hyp0
  have e := eq_one_of_coprime_dvd dp.wk (coprime_dvd_left dp.wk (divs (Nat.gcd_dvd_right i m)).wk flip) (divs (Nat.gcd_dvd_left i m)).wk
  exact lt_irrefl _ _ (lt_congr (.eqRefl one) e (Foundations.NumeralPrimes.num_lt big))

/-- The first two rows sum to one. Subsequent unit rows enter in order. -/
def unitFold (m : ℕ) (z : PTm n → PTm n) : ℕ → PTm n
  | 0 => qone
  | k+1 => if Nat.gcd (k+2) m = 1 then qadd (unitFold m z k) (z (num (k+2))) else unitFold m z k

theorem fold_at (m : ℕ) (hm : 2 ≤ m) (o c : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num m)))
    (k : ℕ) (hk : k+2 ≤ m) :
    let q : PTm n := num m
    let T := entry (block q) o
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum rowBody (num (k+2)) (valueTable (sndT T) q (fstT T) c) ≐
      unitFold m (sample q o c) k := by
  intro q T
  let V := valueTable (sndT T) q (fstT T) c
  let z := sample q o c
  have p : Γ ⊢[PRAAx] q ≐ succ (pred q) := num_pos (by omega : 1 ≤ m)
  have row (r : ℕ) (hr : r < m) := row_at (Γ := Γ) q o c (num r) p (Foundations.NumeralPrimes.num_lt hr)
  induction k with
  | zero =>
    have h0 : Nat.gcd 0 m ≠ 1 := by simp; omega
    have zeroRow := (row 0 (by omega)).eqTrans (RetainedCharacterColumn.sample_at_nonunit q o c zero p ho (nonunit (by omega) h0))
    have oneRow := (row 1 (by omega)).eqTrans (RetainedCharacterColumn.sample_at_identity_residue q o c one p ho (.eqRefl _))
    have first := GaussianRationalFiniteSum.sum_singleton rowBody V zeroRow qzero_canonical
    exact (GaussianRationalFiniteSum.sum_succ rowBody one V).eqTrans ((qadd_congr first oneRow).eqTrans (qzero_add qone qone_canonical))
  | succ k ih =>
    have prev := ih (by omega)
    have r := row (k+2) (by omega)
    have step := GaussianRationalFiniteSum.sum_succ (Γ := Γ) rowBody (num (k+2)) V
    unfold unitFold
    split
    · exact step.eqTrans (qadd_congr prev r)
    · rename_i h
      have zeroRow := r.eqTrans (RetainedCharacterColumn.sample_at_nonunit q o c (num (k+2)) p ho (nonunit (by omega) h))
      have skip := (qadd_congr (.eqRefl _) zeroRow).eqTrans
        (GaussianReciprocalHorner.qadd_zero_right _ (GaussianRationalFiniteSum.sum_canonical rowBody (num (k+2)) V))
      exact (step.eqTrans skip).eqTrans prev

/-- The form consumed by the four-column mass estimate. -/
def readbackLaw (m h y : ℕ) : Prop := ∀ {n : ℕ} {Γ : List (Fm PTm n)} (o c : PTm n),
  (Γ ⊢[PRAAx] lt o (count (num m))) →
  let q : PTm n := num m
  let T := entry (block q) o
  let z := sample q o c
  Γ ⊢[PRAAx] cycleSum (sndT T) q (fstT T) c ≐ cycle (z (one+num h)) (z (num y)) (z (num y+num h))

private theorem offsets (q o c h y a b : PTm n) (ha : Γ ⊢[PRAAx] a ≐ one+h) (hb : Γ ⊢[PRAAx] b ≐ y+h) :
    let z := sample q o c
    Γ ⊢[PRAAx] cycle (z a) (z y) (z b) ≐ cycle (z (one+h)) (z y) (z (y+h)) := by
  intro z
  have arg {u v : PTm n} (e : Γ ⊢[PRAAx] u ≐ v) : Γ ⊢[PRAAx] z u ≐ z v := by
    ipra_congr (sample (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl q,.eqRefl o,.eqRefl c,e] using [subst_sample]
  exact qadd_congr (qadd_congr (qadd_congr (.eqRefl qone) (arg ha)) (.eqRefl _)) (arg hb)

theorem readback_five : readbackLaw 5 1 3 := by
  intro n Γ o c ho
  exact (FiveCharacterCycle.readback o c ho).eqTrans
    (offsets (num 5) o c (num 1) (num 3) (num 2) (num 4) (by ipra_ring) (by ipra_ring))

theorem readback_eight : readbackLaw 8 2 5 := by
  intro n Γ o c ho
  exact (fold_at 8 (by decide) o c ho 6 (by decide)).eqTrans
    (offsets (num 8) o c (num 2) (num 5) (num 3) (num 7) (by ipra_ring) (by ipra_ring))

theorem readback_ten : readbackLaw 10 2 7 := by
  intro n Γ o c ho
  exact (fold_at 10 (by decide) o c ho 8 (by decide)).eqTrans
    (offsets (num 10) o c (num 2) (num 7) (num 3) (num 9) (by ipra_ring) (by ipra_ring))

theorem readback_twelve : readbackLaw 12 4 7 := by
  intro n Γ o c ho
  exact (fold_at 12 (by decide) o c ho 10 (by decide)).eqTrans
    (offsets (num 12) o c (num 4) (num 7) (num 5) (num 11) (by ipra_ring) (by ipra_ring))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourUnitCharacterCycle
