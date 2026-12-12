import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticTraceScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFourierShiftRows
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PlusPower

/-! Produce the actual signed coefficient pair at each stored
quadratic row when the two relative tests clear coprime scales. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumIntegralCoordinateRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (multiply represents)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalNormalForm (wellFormed)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf)
open TerminalVacuumFourierShiftRows (read)
open TerminalVacuumQuadraticTraceScale (trace betaTrace numeratorA numeratorB twist_scales)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaled (D a : PTm n) := multiply (normalize (ZT.ofNat D) one) a

private theorem represents_at_one (a : PTm n) (int : Γ ⊢[PRAAx] denominatorOf a ≐ one) :
    Γ ⊢[PRAAx] represents a (numeratorOf a) one := by
  ipra_rw [← int]
  exact RationalRepresentations.represents_self a

/-- If the actual integer multiple has denominator one, its stored
signed numerator is a denominator certificate for the original code. -/
theorem scaled_certificate (D a : PTm n) (int : Γ ⊢[PRAAx] denominatorOf (scaled D a) ≐ one) :
    Γ ⊢[PRAAx] represents a (numeratorOf (scaled D a)) D := by
  let u := ZT.ofNat D
  let v := numeratorOf a
  let E := denominatorOf a
  have rep := RationalRepresentations.represents_multiply (Γ := Γ) (normalize u one) a u v one E
    (normalize_preserves_value u one (le_refl one)) (RationalRepresentations.represents_self a)
  have eq := ZT.toZ_eq rep
  change ZT.toZ Γ ((u*v)*ZT.ofNat (denominatorOf (scaled D a))) =
    ZT.toZ Γ (numeratorOf (scaled D a)*ZT.ofNat (one*E)) at eq
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul,natEq int,Q.mk_one,map_one,mul_one] at eq
  ipra_lc [represents,u,v,E] -eq

def integerPair (a : PTm n) := pairT (numeratorOf a).pos (numeratorOf a).neg

def pairBody : PTm 2 :=
  RationalArithmetic.select (Signum.sg (var 0)) (fstT (var 1)) (sndT (var 1))

def row (a b : PTm n) := sequence pairBody two (pairT (integerPair b) (integerPair a))

def rowBody : PTm 2 :=
  row (entry (entry (var 1) (var 0)) one) (entry (entry (var 1) (var 0)) zero)

def table (G m : PTm n) := sequence rowBody m G

private theorem subst_integerPair {r : ℕ} (σ : Fin n → PTm r) (a : PTm n) :
    Syn.subst σ (integerPair a) = integerPair (Syn.subst σ a) := by
  simp only [integerPair,subst_pairT]
  rw [show Syn.subst σ (numeratorOf a).pos = (numeratorOf (Syn.subst σ a)).pos from
    congrArg ZT.pos (subst_numeratorOf σ a),
    show Syn.subst σ (numeratorOf a).neg = (numeratorOf (Syn.subst σ a)).neg from
      congrArg ZT.neg (subst_numeratorOf σ a)]
ipra_subst row [subst_integerPair,one,two,PTm.subst_succ,PTm.subst_zero]

private theorem row_at (G m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (table G m) i ≐ row (entry (entry G i) one) (entry (entry G i) zero) := by
  simpa only [table,rowBody,inst2,subst_row,subst_entry,PTm.subst_succ,PTm.subst_zero,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,one] using sequence_decode rowBody hi

private theorem pair_at (a b j : PTm n) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] entry (row a b) j ≐
      RationalArithmetic.select (Signum.sg j) (integerPair b) (integerPair a) := by
  refine (sequence_decode pairBody hj).eqTrans ?_
  ipra_eval [pairBody,RationalArithmetic.subst_select,Signum.sg]

private theorem coefficient_at (G m i j a : PTm n)
    (cell : Γ ⊢[PRAAx] entry (entry (table G m) i) j ≐ integerPair a) :
    Γ ⊢[PRAAx] ZT.eq (read (table G m) i j) (numeratorOf a) := by
  have first := (congrFst cell).eqTrans (fst_pair (numeratorOf a).pos (numeratorOf a).neg)
  have second := (congrSnd cell).eqTrans (snd_pair (numeratorOf a).pos (numeratorOf a).neg)
  exact congrAdd first second.eqSymm

/-- The stored table is the signed layout consumed by the Fourier
coordinate program, with the quadratic coefficient in its first slot. -/
theorem table_signed (G m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] ZT.eq (read (table G m) i one) (numeratorOf (entry (entry G i) one)) ⋏
      ZT.eq (read (table G m) i zero) (numeratorOf (entry (entry G i) zero)) := by
  let a := entry (entry G i) one
  let b := entry (entry G i) zero
  have rowRead := row_at G m i hi
  have left := (entry_congr rowRead (.eqRefl one)).eqTrans
    ((pair_at a b one (Order.lt_succ_of_le (le_refl one))).eqTrans (RationalArithmetic.select_one _ _ _ (Signum.sg_succ zero)))
  have right := (entry_congr rowRead (.eqRefl zero)).eqTrans
    ((pair_at a b zero (zero_lt_succ one)).eqTrans (RationalArithmetic.select_zero _ _ _ Signum.sg_zero))
  exact .andI (coefficient_at G m i one a left) (coefficient_at G m i zero b right)

/-- The two partial trace tests imply integrality of both literal
coefficients at each stored row, using the coprime conductor power. -/
theorem integral_pair (d P m a b : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hP : Γ ⊢[PRAAx] le one P)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7) (cop : Γ ⊢[PRAAx] gcd d P ≐ one)
    (ha : Γ ⊢[PRAAx] wellFormed a) (hb : Γ ⊢[PRAAx] wellFormed b)
    (tu : Γ ⊢[PRAAx] denominatorOf (trace a b) ≐ one)
    (tv : Γ ⊢[PRAAx] denominatorOf (betaTrace (half d) a b) ≐ one)
    (ca : Γ ⊢[PRAAx] denominatorOf (scaled (pw P m) a) ≐ one)
    (cb : Γ ⊢[PRAAx] denominatorOf (scaled (pw P m) b) ≐ one) :
    Γ ⊢[PRAAx] (a ≐ normalize (numeratorOf a) one) ⋏ (b ≐ normalize (numeratorOf b) one) := by
  let D := pw P m
  have hD : Γ ⊢[PRAAx] le one D := pw_one_le hP m
  have hcop := LeanProofs.IPRA.AnalyticNumberTheory.PlusPower.cop_pow (Common.pos_of_one_le hd) cop m
  have quad := twist_scales d a b _ _ class7 (represents_at_one _ tu) (represents_at_one _ tv)
  exact .andI
    (RationalCoprimeDenominators.read_integer a d D _ _ hd hD hcop ha quad.andE₁ (scaled_certificate D a ca))
    (RationalCoprimeDenominators.read_integer b d D _ _ hd hD hcop hb quad.andE₂ (scaled_certificate D b cb))

private theorem normalize_congr_signed (u v : ZT n) (e : Γ ⊢[PRAAx] ZT.eq u v) :
    Γ ⊢[PRAAx] normalize u one ≐ normalize v one := by
  let R := normalize u one
  let h := le_refl (Γ := Γ) one
  have rep := normalize_preserves_value u one h
  have same : Γ ⊢[PRAAx] represents R v one := by
    ipra_lc [represents] ZT.toZ_eq rep-Groth.ι (IPRA.Q.mk Γ (denominatorOf R))*ZT.toZ_eq e
  exact RationalSignedCommonDenominator.represented_normalize R one v h
    (RationalNormalForm.normalize_well_formed u one h) same

/-- Once the two relative trace certificates are paid at a row,
the native Fourier table evaluates back to both original rational cells. -/
theorem table_integral_read (d P f G m i : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hP : Γ ⊢[PRAAx] le one P)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7) (cop : Γ ⊢[PRAAx] gcd d P ≐ one)
    (hi : Γ ⊢[PRAAx] lt i m) :
    let a := entry (entry G i) one
    let b := entry (entry G i) zero
    (Γ ⊢[PRAAx] wellFormed a) → (Γ ⊢[PRAAx] wellFormed b) →
    (Γ ⊢[PRAAx] denominatorOf (trace a b) ≐ one) →
    (Γ ⊢[PRAAx] denominatorOf (betaTrace (half d) a b) ≐ one) →
    (Γ ⊢[PRAAx] denominatorOf (scaled (pw P f) a) ≐ one) →
    (Γ ⊢[PRAAx] denominatorOf (scaled (pw P f) b) ≐ one) →
    (Γ ⊢[PRAAx] (normalize (read (table G m) i one) one ≐ a) ⋏
      (normalize (read (table G m) i zero) one ≐ b)) := by
  intro a b ha hb tu tv ca cb
  have int := integral_pair d P f a b hd hP class7 cop ha hb tu tv ca cb
  have readback := table_signed G m i hi
  exact .andI ((normalize_congr_signed _ _ readback.andE₁).eqTrans int.andE₁.eqSymm)
    ((normalize_congr_signed _ _ readback.andE₂).eqTrans int.andE₂.eqSymm)

#print axioms scaled_certificate
#print axioms integral_pair
#print axioms table_integral_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumIntegralCoordinateRows
