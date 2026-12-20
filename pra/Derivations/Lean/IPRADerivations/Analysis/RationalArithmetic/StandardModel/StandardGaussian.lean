import IPRADerivations.Foundations.StandardModel.StandardArithmetic
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHorner
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalL1
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticDivision
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Standard-model reading of Gaussian rational codes

The readback interprets each represented signed numerator and positive
natural denominator in the standard natural-number model.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardGaussian

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue term_subst naturalTerms naturalTerms_sound)
open StandardArithmetic
open RationalSupMetric (numeratorOf denominatorOf)
open ComplexLogarithmRemainder (code re im)
open scoped Fm

variable {k l : Nat}

noncomputable def readInteger (u : ZT k) (e : Fin k → Nat) : ℝ :=
  (termValue u.pos e : ℝ) - (termValue u.neg e : ℝ)

theorem readInteger_mul (u v : ZT k) (e : Fin k → Nat) :
    readInteger (u*v) e = readInteger u e * readInteger v e := by
  change (termValue (u.pos*v.pos+u.neg*v.neg) e : ℝ) -
    (termValue (u.pos*v.neg+u.neg*v.pos) e : ℝ) = _
  simp only [eval_add, eval_mul, Nat.cast_add, Nat.cast_mul, readInteger]
  ring

theorem readInteger_nat (t : PTm k) (e : Fin k → Nat) :
    readInteger (ZT.ofNat t) e = (termValue t e : ℝ) := by
  simp only [readInteger, ZT.ofNat, eval_zero, Nat.cast_zero, _root_.sub_zero]

private theorem readInteger_eq_model (u v : ZT k) (e : Fin k → Nat)
    (h : naturalTerms.Holds (ZT.eq u v) e) : readInteger u e = readInteger v e := by
  have h' : termValue (u.pos + v.neg) e = termValue (v.pos + u.neg) e := h
  rw [eval_add, eval_add] at h'
  have h'' : (termValue u.pos e : ℝ) + termValue v.neg e = termValue v.pos e + termValue u.neg e := by
    exact_mod_cast h'
  unfold readInteger
  linarith

theorem readInteger_eq (u v : ZT k) (e : Fin k → Nat)
    (h : ([] : List (Fm PTm k)) ⊢[PRAAx] ZT.eq u v) : readInteger u e = readInteger v e :=
  readInteger_eq_model u v e (naturalTerms_sound h e (by simp))

noncomputable def readRational (q : PTm k) (e : Fin k → Nat) : ℝ :=
  readInteger (numeratorOf q) e / (termValue (denominatorOf q) e : ℝ)

/-- Read the two exact normalized rationals in the original Gaussian code. -/
noncomputable def readGaussian (q : PTm k) (e : Fin k → Nat) : ℂ :=
  ⟨readRational (fstT q) e, readRational (sndT q) e⟩

theorem readRational_subst (q : PTm k) (σ : Fin k → PTm l) (e : Fin l → Nat) :
    readRational (Syn.subst σ q) e = readRational q (fun i => termValue (σ i) e) := by
  simp only [readRational, readInteger, numeratorOf, denominatorOf, ← subst_fstT, ← subst_sndT,
    ← PTm.subst_succ, term_subst]

theorem readGaussian_subst (q : PTm k) (σ : Fin k → PTm l) (e : Fin l → Nat) :
    readGaussian (Syn.subst σ q) e = readGaussian q (fun i => termValue (σ i) e) := by
  simp only [readGaussian, ← subst_fstT, ← subst_sndT, readRational_subst]

theorem readRational_of_value_eq (e : Fin k → Nat) {u v : PTm k} (h : termValue u e = termValue v e) :
    readRational u e = readRational v e := by
  have read (x : PTm k) : readRational x e = readRational (Syn.var 0 : PTm 1) (fun _ => termValue x e) := by
    simpa only [Syn.subst_var] using readRational_subst (Syn.var 0 : PTm 1) (fun _ => x) e
  rw [read u, read v, h]

/-- Decode a natural number as a Gaussian rational code. -/
noncomputable def decodeGaussian (x : Nat) : ℂ := readGaussian (Syn.var 0 : PTm 1) (fun _ => x)

theorem readGaussian_term (q : PTm k) (e : Fin k → Nat) :
    readGaussian q e = decodeGaussian (termValue q e) := by
  simpa only [decodeGaussian, Syn.subst_var] using readGaussian_subst (Syn.var 0 : PTm 1) (fun _ => q) e

theorem readGaussian_of_value_eq (e : Fin k → Nat) {u v : PTm k} (h : termValue u e = termValue v e) :
    readGaussian u e = readGaussian v e := by
  rw [readGaussian_term u, readGaussian_term v, h]

theorem readGaussian_inst2 (C : PTm 2) (x y : PTm k) (e : Fin k → Nat) :
    readGaussian (inst2 C x y) e = readGaussian C ![termValue x e, termValue y e] := by
  rw [readGaussian_term, eval_inst2, readGaussian_term]

/-- A derivation in a context true at this valuation preserves the Gaussian value. -/
theorem readGaussian_of_derivation {Γ : List (Fm PTm k)} (u v : PTm k) (e : Fin k → Nat)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e) (h : Γ ⊢[PRAAx] u ≐ v) :
    readGaussian u e = readGaussian v e :=
  readGaussian_of_value_eq e (naturalTerms_sound h e valid)

theorem readRational_congr {q r : PTm k} (e : Fin k → Nat)
    (h : ([] : List (Fm PTm k)) ⊢[PRAAx] q ≐ r) : readRational q e = readRational r e :=
  readRational_of_value_eq e (StandardArithmetic.eval_eq e h)

theorem readGaussian_congr {q r : PTm k} (e : Fin k → Nat)
    (h : ([] : List (Fm PTm k)) ⊢[PRAAx] q ≐ r) : readGaussian q e = readGaussian r e :=
  readGaussian_of_value_eq e (StandardArithmetic.eval_eq e h)

theorem read_represented_model (q : PTm k) (u : ZT k) (D : PTm k) (e : Fin k → Nat)
    (h : naturalTerms.Holds (RationalArithmetic.represents q u D) e)
    (hD : 0 < termValue D e) : readRational q e = readInteger u e / (termValue D e : ℝ) := by
  have hd : 0 < (termValue (denominatorOf q) e : ℝ) := by
    rw [denominatorOf, eval_succ]
    positivity
  have ev := readInteger_eq_model _ _ e h
  simp only [readInteger_mul, readInteger_nat] at ev
  exact (div_eq_div_iff hd.ne' (by exact_mod_cast hD.ne')).2 ev.symm

theorem read_represented (q : PTm k) (u : ZT k) (D : PTm k) (e : Fin k → Nat)
    (h : ([] : List (Fm PTm k)) ⊢[PRAAx] RationalArithmetic.represents q u D)
    (hD : 0 < termValue D e) : readRational q e = readInteger u e / (termValue D e : ℝ) :=
  read_represented_model q u D e (naturalTerms_sound h e (by simp)) hD

theorem read_code (x y : ZT k) (e : Fin k → Nat) :
    readInteger (re (code x y)) e = readInteger x e ∧ readInteger (im (code x y)) e = readInteger y e := by
  let xy := pairT (pairT x.pos x.neg) (pairT y.pos y.neg)
  have hx : ([] : List (Fm PTm k)) ⊢[PRAAx] fstT xy ≐ pairT x.pos x.neg := fst_pair _ _
  have hy : ([] : List (Fm PTm k)) ⊢[PRAAx] sndT xy ≐ pairT y.pos y.neg := snd_pair _ _
  have xr := StandardArithmetic.eval_eq e ((congrFst hx).eqTrans (fst_pair x.pos x.neg))
  have xi := StandardArithmetic.eval_eq e ((congrSnd hx).eqTrans (snd_pair x.pos x.neg))
  have yr := StandardArithmetic.eval_eq e ((congrFst hy).eqTrans (fst_pair y.pos y.neg))
  have yi := StandardArithmetic.eval_eq e ((congrSnd hy).eqTrans (snd_pair y.pos y.neg))
  change (↑(termValue (fstT (fstT xy)) e) - ↑(termValue (sndT (fstT xy)) e) = readInteger x e) ∧
    (↑(termValue (fstT (sndT xy)) e) - ↑(termValue (sndT (sndT xy)) e) = readInteger y e)
  rw [xr, xi, yr, yi]
  exact ⟨rfl, rfl⟩

theorem read_ofGaussian (x y : ZT k) (D : PTm k) (e : Fin k → Nat)
    (hd : ([] : List (Fm PTm k)) ⊢[PRAAx] le one D) :
    readGaussian (GaussianRationalHorner.ofGaussian (code x y) D) e =
      ⟨readInteger x e / (termValue D e : ℝ), readInteger y e / (termValue D e : ℝ)⟩ := by
  have h := GaussianRationalHorner.ofGaussian_represents (code x y) D hd
  have hp : 0 < termValue D e := (holds_le _ _ e).1 (naturalTerms_sound hd e (by simp))
  apply Complex.ext
  · exact (read_represented _ _ D e h.andE₁ hp).trans (by rw [(read_code x y e).1])
  · exact (read_represented _ _ D e h.andE₂ hp).trans (by rw [(read_code x y e).2])

/-- Read the indicated Gaussian representation in the standard natural-number model. -/
theorem readGaussian_represented_model (q a d : PTm k) (e : Fin k → Nat)
    (h : naturalTerms.Holds (GaussianRationalHorner.represents q a d) e)
    (hd : 0 < termValue d e) :
    readGaussian q e = ⟨readInteger (re a) e / (termValue d e : ℝ),
      readInteger (im a) e / (termValue d e : ℝ)⟩ :=
  Complex.ext (read_represented_model _ _ _ e h.1 hd) (read_represented_model _ _ _ e h.2 hd)

/-- A Gaussian code with the indicated numerator and positive denominator reads as their quotient. -/
theorem readGaussian_represented (q a d : PTm k) (e : Fin k → Nat)
    (h : ([] : List (Fm PTm k)) ⊢[PRAAx] GaussianRationalHorner.represents q a d)
    (hd : 0 < termValue d e) :
    readGaussian q e = ⟨readInteger (re a) e / (termValue d e : ℝ),
      readInteger (im a) e / (termValue d e : ℝ)⟩ :=
  readGaussian_represented_model q a d e (naturalTerms_sound h e (by simp)) hd

theorem readInteger_add (x y : ZT k) (e : Fin k → Nat) :
    readInteger (x+y) e = readInteger x e + readInteger y e := by
  change (termValue (x.pos+y.pos) e : ℝ) - termValue (x.neg+y.neg) e = _
  simp only [eval_add, Nat.cast_add, readInteger]
  ring

theorem readInteger_neg (x : ZT k) (e : Fin k → Nat) :
    readInteger (-x) e = -readInteger x e := by
  change (termValue x.neg e : ℝ) - termValue x.pos e = _
  unfold readInteger
  ring

theorem readInteger_sub (x y : ZT k) (e : Fin k → Nat) :
    readInteger (x-y) e = readInteger x e - readInteger y e := by
  change readInteger (x + -y) e = _
  rw [readInteger_add, readInteger_neg, sub_eq_add_neg]

/-- Read a Gaussian integer numerator as a complex number. -/
noncomputable def readGaussianInteger (z : PTm k) (e : Fin k → Nat) : ℂ :=
  ⟨readInteger (re z) e, readInteger (im z) e⟩

theorem readGaussianInteger_code (x y : ZT k) (e : Fin k → Nat) :
    readGaussianInteger (code x y) e = ⟨readInteger x e, readInteger y e⟩ :=
  Complex.ext (read_code x y e).1 (read_code x y e).2

private theorem readGaussianInteger_mul (a b : PTm k) (e : Fin k → Nat) :
    readGaussianInteger (ComplexLogarithmRemainder.mul a b) e =
      readGaussianInteger a e * readGaussianInteger b e := by
  rw [ComplexLogarithmRemainder.mul, readGaussianInteger_code, readInteger_sub, readInteger_add,
    readInteger_mul, readInteger_mul, readInteger_mul, readInteger_mul]
  rfl

private theorem readGaussianInteger_add (a b : PTm k) (e : Fin k → Nat) :
    readGaussianInteger (ComplexLogarithmRemainder.add a b) e =
      readGaussianInteger a e + readGaussianInteger b e := by
  rw [ComplexLogarithmRemainder.add, readGaussianInteger_code, readInteger_add, readInteger_add]
  rfl

theorem readGaussianInteger_neg (a : PTm k) (e : Fin k → Nat) :
    readGaussianInteger (ComplexLogarithmRemainder.neg a) e = -readGaussianInteger a e := by
  rw [ComplexLogarithmRemainder.neg, readGaussianInteger_code, readInteger_neg, readInteger_neg]
  rfl

private theorem readGaussianInteger_scale (d a : PTm k) (e : Fin k → Nat) :
    readGaussianInteger (ComplexLogarithmRemainder.scale d a) e =
      Complex.ofReal (termValue d e : ℝ) * readGaussianInteger a e := by
  rw [ComplexLogarithmRemainder.scale, readGaussianInteger_code, readInteger_mul, readInteger_mul,
    readInteger_nat]
  exact Complex.ext (by simp [readGaussianInteger, Complex.mul_re]) (by simp [readGaussianInteger, Complex.mul_im])

theorem read_code_fraction_model (q a D : PTm k) (e : Fin k → Nat)
    (h : naturalTerms.Holds (GaussianRationalHorner.represents q a D) e) (hD : 0 < termValue D e) :
    readGaussian q e = readGaussianInteger a e / Complex.ofReal (termValue D e : ℝ) := by
  rw [readGaussian_represented_model _ _ _ e h hD]
  exact Complex.ext (by simp [readGaussianInteger]) (by simp [readGaussianInteger])

theorem read_code_fraction (q a D : PTm k) (e : Fin k → Nat)
    (h : ([] : List (Fm PTm k)) ⊢[PRAAx] GaussianRationalHorner.represents q a D)
    (hD : ([] : List (Fm PTm k)) ⊢[PRAAx] le one D) :
    readGaussian q e = readGaussianInteger a e / Complex.ofReal (termValue D e : ℝ) :=
  read_code_fraction_model q a D e (naturalTerms_sound h e (by simp))
    ((holds_le _ _ e).1 (naturalTerms_sound hD e (by simp)))

theorem read_raw (q : PTm k) (e : Fin k → Nat) :
    readGaussian q e = readGaussianInteger (GaussianRationalL1.rawGaussian q) e /
      Complex.ofReal (termValue (GaussianRationalL1.rawDen q) e : ℝ) :=
  read_code_fraction _ _ _ e (GaussianRationalL1.raw_represents q) (GaussianRationalL1.raw_den_positive q)

theorem read_qnegative (q : PTm k) (e : Fin k → Nat) :
    readGaussian (GaussianRationalMetric.qnegative q) e = -readGaussian q e := by
  have neg := GaussianRationalMetric.qnegative_represents q _ _
    (GaussianRationalL1.raw_represents (Γ := []) q)
  rw [read_code_fraction _ _ _ e neg (GaussianRationalL1.raw_den_positive q),
    readGaussianInteger_neg, neg_div, read_raw q e]

theorem read_qmul (q r : PTm k) (e : Fin k → Nat) :
    readGaussian (GaussianRationalHorner.qmul q r) e = readGaussian q e * readGaussian r e := by
  have h := GaussianRationalHorner.qmul_represents (Γ := []) q r _ _ _ _
    (GaussianRationalL1.raw_den_positive q) (GaussianRationalL1.raw_den_positive r)
    (GaussianRationalL1.raw_represents q) (GaussianRationalL1.raw_represents r)
  have hp := GaussianRationalHorner.positive_product (Γ := []) _ _
    (GaussianRationalL1.raw_den_positive q) (GaussianRationalL1.raw_den_positive r)
  rw [read_code_fraction _ _ _ e h hp, readGaussianInteger_mul, eval_mul, Nat.cast_mul,
    Complex.ofReal_mul, read_raw q e, read_raw r e, mul_div_mul_comm]

theorem read_qadd (q r : PTm k) (e : Fin k → Nat) :
    readGaussian (GaussianRationalHorner.qadd q r) e = readGaussian q e + readGaussian r e := by
  let A := GaussianRationalL1.rawDen q
  let B := GaussianRationalL1.rawDen r
  have hA : ([] : List (Fm PTm k)) ⊢[PRAAx] le one A := GaussianRationalL1.raw_den_positive q
  have hB : ([] : List (Fm PTm k)) ⊢[PRAAx] le one B := GaussianRationalL1.raw_den_positive r
  have hp := GaussianRationalHorner.positive_product _ _ hA hB
  have hq := GaussianRationalHorner.represents_rescale (Γ := []) q (GaussianRationalL1.rawGaussian q) A B
    (GaussianRationalL1.raw_represents q)
  have hr := GaussianRationalHorner.represents_rescale (Γ := []) r (GaussianRationalL1.rawGaussian r) B A
    (GaussianRationalL1.raw_represents r)
  have addRep := GaussianRationalHorner.qadd_represents q r _ _ (A*B) hp hq
    (GaussianRationalHorner.represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _)
      (LeanProofs.IPRA.mul_comm B A) hr)
  rw [read_code_fraction _ _ _ e addRep hp, readGaussianInteger_add, readGaussianInteger_scale,
    readGaussianInteger_scale, eval_mul, Nat.cast_mul, Complex.ofReal_mul, read_raw q e, read_raw r e]
  have hapos : 0 < termValue A e := (holds_le _ _ e).1 (naturalTerms_sound hA e (by simp))
  have hbpos : 0 < termValue B e := (holds_le _ _ e).1 (naturalTerms_sound hB e (by simp))
  have ha : Complex.ofReal (termValue A e : ℝ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by exact_mod_cast hapos.ne')
  have hb : Complex.ofReal (termValue B e : ℝ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by exact_mod_cast hbpos.ne')
  change (_ * _ + _ * _) / (Complex.ofReal (termValue A e : ℝ) * Complex.ofReal (termValue B e : ℝ)) =
    _ / Complex.ofReal (termValue A e : ℝ) + _ / Complex.ofReal (termValue B e : ℝ)
  field_simp

theorem read_qone (e : Fin k → Nat) :
    readGaussian (GaussianRationalSyntheticDivision.qone : PTm k) e = 1 := by
  rw [GaussianRationalSyntheticDivision.qone, ComplexLogarithmRemainder.oneCode,
    read_ofGaussian _ _ _ e (le_refl _), readInteger_nat, readInteger_nat, eval_zero,
    Nat.cast_zero, _root_.zero_div]
  apply Complex.ext <;> simp [one]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardGaussian
