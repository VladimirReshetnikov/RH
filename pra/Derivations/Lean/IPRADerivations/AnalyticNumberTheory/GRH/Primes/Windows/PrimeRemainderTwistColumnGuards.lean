import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticCharacter
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue
import IPRADerivations.DiophantineNumberTheory.ModularCertificate
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterProgressionColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderHarmonicBound
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalLagrangeCardinals
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! Support and inverse-residue facts for the actual quadratic-twist
character-column projection. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTwistColumnGuards

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (inv inv_spec gcd_one_left)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (gcd_rem)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_mul_congr2)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem identity_unit (x q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] rem x q ≐ rem one q) :
    Γ ⊢[PRAAx] gcd x q ≐ one := by
  let p := Common.pos_of_one_le hq
  exact (gcd_rem p x).eqSymm.eqTrans
    ((LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep.congrGcd h (.eqRefl q)).eqTrans ((gcd_rem p one).eqTrans (gcd_one_left q)))

/-- The signed quadratic summands in the residue-one progression vanish
off the unit group of the product modulus. -/
theorem quadratic_parts_nonunit (x q d : PTm n)
    (hx : Γ ⊢[PRAAx] le one x) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] neg (gcd x (q*d) ≐ one)) :
    let on := eqb (rem x q) (rem one q)
    Γ ⊢[PRAAx] (on*inst2 quadP x d ≐ zero) ⋏ (on*inst2 quadM x d ≐ zero) := by
  intro on
  refine (eq_or_ne (rem x q) (rem one q)).orE ?_ ?_
  · let Δ := (rem x q ≐ rem one q) :: Γ
    have bad : Δ ⊢[PRAAx] neg (gcd x d ≐ one) := by
      apply Prf.impI
      exact .impE h.wk.wk
        (coprime_mul (Common.pos_of_one_le hx.wk.wk) (identity_unit x q hq.wk.wk Prf.hyp1) Prf.hyp0)
    have split : Δ ⊢[PRAAx] inst2 quadP x d+inst2 quadM x d ≐ zero :=
      (qc_quad_split x d).eqTrans (eqb_of_ne bad)
    have p := le_congr (.eqRefl _) split (le_add_right (inst2 quadP x d) (inst2 quadM x d))
    have m := le_congr (.eqRefl _) split (le_add_left (inst2 quadM x d) (inst2 quadP x d))
    exact .andI
      ((congrMul (.eqRefl on) ((monus_zero _).eqSymm.eqTrans p)).eqTrans (mul_zero _))
      ((congrMul (.eqRefl on) ((monus_zero _).eqSymm.eqTrans m)).eqTrans (mul_zero _))
  · have off : neg (rem x q ≐ rem one q) :: Γ ⊢[PRAAx] on ≐ zero := eqb_of_ne Prf.hyp0
    exact .andI ((congrMul off (.eqRefl _)).eqTrans (zero_mul _))
      ((congrMul off (.eqRefl _)).eqTrans (zero_mul _))

/-- To evaluate a residue column at a guarded unit address, multiply by
the existing object inverse and use the identity column. -/
theorem inverse_identity_iff (x g Q : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q)
    (hg : Γ ⊢[PRAAx] gcd g Q ≐ one)
    (hr : Γ ⊢[PRAAx] lt g Q) :
    Γ ⊢[PRAAx] Fm.iff (rem (x*inv g Q) Q ≐ rem one Q) (rem x Q ≐ g) := by
  let v := inv g Q
  let pos := Common.pos_of_one_le (le_trans (le_succ_self one) hQ)
  have inverse : Γ ⊢[PRAAx] rem (g*v) Q ≐ rem one Q := inv_spec hQ hg
  have read : Γ ⊢[PRAAx] rem g Q ≐ g := (Division.div_mod_of_lt pos hr).andE₂
  refine .iffI (.impI ?_) (.impI ?_)
  · let Δ := (rem (x*v) Q ≐ rem one Q) :: Γ
    have move : Δ ⊢[PRAAx] rem (g*(x*v)) Q ≐ rem (g*one) Q :=
      rem_mul_congr2 pos.wk (.eqRefl (rem g Q)) Prf.hyp0
    have undo : Δ ⊢[PRAAx] rem (g*(x*v)) Q ≐ rem x Q :=
      (congrAp2 remF (by ipra_ring : Δ ⊢[PRAAx] g*(x*v) ≐ x*(g*v)) (.eqRefl _)).eqTrans
        ((rem_mul_congr2 pos.wk (.eqRefl (rem x Q)) inverse.wk).eqTrans
          (congrAp2 remF (Common.mul_one_right x) (.eqRefl _)))
    exact undo.eqSymm.eqTrans (move.eqTrans
      ((congrAp2 remF (Common.mul_one_right g) (.eqRefl _)).eqTrans read.wk))
  · let Δ := (rem x Q ≐ g) :: Γ
    exact (rem_mul_congr2 pos.wk ((Prf.hyp0 : Δ ⊢[PRAAx] rem x Q ≐ g).eqTrans read.eqSymm.wk)
      (.eqRefl (rem v Q))).eqTrans inverse.wk

/-- The inverse selector is itself an admissible positive unit for the
original retained sampled character row. -/
theorem inverse_positive_unit (g Q : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (hg : Γ ⊢[PRAAx] gcd g Q ≐ one) :
    Γ ⊢[PRAAx] le one (inv g Q) ⋏ (gcd (inv g Q) Q ≐ one) := by
  have prod := identity_unit (g*inv g Q) Q (le_trans Common.one_le_two hQ) (inv_spec hQ hg)
  have unit := Euler.cop_of_mul hQ prod
  exact .andI (Common.one_le_of_pos (Euler.pos_of_cop hQ unit)) unit

open LeanProofs.IPRA.Analysis
open GeneratedExponentTables (count)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)
open RetainedCharacterColumn (characterColumn)
open RetainedCharacterProgressionColumn (residueBit progressionValue residue_iff_identity
  column_against_progression_relative)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open StandardGaussianFiniteFolds (naturalPoint)
open NonprincipalExponentCoefficient (subst_naturalPoint)

/-- At every live residue address, the complete original generated
character column recovers the delta for that address at the same relative
precision, by an actual modular inverse. -/
theorem inverse_column_against_delta (x g Q p s : PTm n)
    (hx : Γ ⊢[PRAAx] le one x)
    (hQ : Γ ⊢[PRAAx] le two Q)
    (hg : Γ ⊢[PRAAx] gcd g Q ≐ one)
    (hr : Γ ⊢[PRAAx] lt g Q)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision Q s)) p) :
    Γ ⊢[PRAAx] distanceBounded (characterColumn Q p (x*inv g Q))
      (naturalPoint (succ (count Q)*eqb (rem x Q) g)) (succ (count Q)) (pw two s) := by
  let v := inv g Q
  let z := x*v
  have hQ' := le_trans Common.one_le_two hQ
  have hz : Γ ⊢[PRAAx] le one z :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hx (inverse_positive_unit g Q hQ hg).andE₁)
  have witness := residue_iff_identity z Q hz hQ'
  have matching := inverse_identity_iff x g Q hQ hg hr
  let A := rem (monus z one) Q
  let B := rem x Q
  have b : Γ ⊢[PRAAx] eqb A zero ≐ eqb B g := by
    refine (eq_or_ne B g).orE ?_ ?_
    · exact (eqb_of_eq (witness.wk.iffMpr (matching.wk.iffMpr Prf.hyp0))).eqTrans
        (eqb_of_eq Prf.hyp0).eqSymm
    · have off : neg (B ≐ g) :: Γ ⊢[PRAAx] neg (A ≐ zero) :=
        .impI (.impE Prf.hyp1 (matching.wk.wk.iffMp (witness.wk.wk.iffMp Prf.hyp0)))
      exact (eqb_of_ne off).eqTrans (eqb_of_ne Prf.hyp0).eqSymm
  have read : Γ ⊢[PRAAx] progressionValue Q z ≐ naturalPoint (succ (count Q)*eqb B g) := by
    unfold progressionValue residueBit
    ipra_congr (naturalPoint (var 0) : PTm 1)
      with [congrMul (.eqRefl (succ (count Q))) b] using [subst_naturalPoint]
  exact distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _)
    (column_against_progression_relative Q p z s hQ' hz hp)

/-- The selected residue of a positive product modulus has the same
progression test and both original quadratic columns as the input. -/
theorem quadratic_columns_at_product_residue (x q d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le one d) :
    let g := rem x (q*d)
    Γ ⊢[PRAAx] (rem g q ≐ rem x q) ⋏
      (inst2 quadP g d ≐ inst2 quadP x d) ⋏ (inst2 quadM g d ≐ inst2 quadM x d) := by
  intro g
  let Q := q*d
  let qpos := Common.pos_of_one_le hq
  let dpos := Common.pos_of_one_le hd
  have hQ : Γ ⊢[PRAAx] le one Q :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hq hd)
  let Qpos := Common.pos_of_one_le hQ
  have atq : Γ ⊢[PRAAx] rem g q ≐ rem x q :=
    Division.rem_rem_of_mul qpos Qpos (.eqRefl Q)
  have atd : Γ ⊢[PRAAx] rem g d ≐ rem x d :=
    Division.rem_rem_of_mul dpos Qpos (mul_comm q d)
  have deq : Γ ⊢[PRAAx] gcd g d ≐ gcd x d :=
    (gcd_rem dpos g).eqSymm.eqTrans
      ((LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep.congrGcd atd (.eqRefl _)).eqTrans (gcd_rem dpos x))
  have remBit : Γ ⊢[PRAAx] rb d (rem g d) ≐ rb d (rem x d) := by
    ipra_congr (rb (var 0) (var 1) : PTm 2)
      with [.eqRefl d,atd] using [rb,Foundations.BoundedReflection.exB,subst_ap2,subst_pairT]
  have bit : Γ ⊢[PRAAx] rb d g ≐ rb d x :=
    (qc_rb_rem g dpos).eqSymm.eqTrans (remBit.eqTrans (qc_rb_rem x dpos))
  have units := Common.congrEqb deq (.eqRefl one)
  refine .andI atq (.andI ?_ ?_)
  · rw [inst2_quadP,inst2_quadP]
    exact congrMul units bit
  · rw [inst2_quadM,inst2_quadM]
    exact congrMul units (congrMonus (.eqRefl _) bit)

/-- Recombine the untreated residue indicator with the two actual
signed quadratic columns, in the original natural arithmetic. -/
theorem twisted_residue_signed_split (d q x : PTm n) :
    let on := eqb (rem x q) (rem one q)
    Γ ⊢[PRAAx] PrimeRemainderHarmonicBound.twistedResidue d q x+on*inst2 quadP x d ≐
      on+on*inst2 quadM x d := by
  intro on
  let a := inst2 quadP x d
  let b := inst2 quadM x d
  have cap : Γ ⊢[PRAAx] le a one :=
    le_trans (le_congr (.eqRefl _) (qc_quad_split x d) (le_add_right a b))
      (Common.eqb_le_one (gcd x d) one)
  have exactOne : Γ ⊢[PRAAx] one ≐ a+monus one a := eq_add_of_le cap
  have core : Γ ⊢[PRAAx] monus one a+b+a ≐ one+b :=
    (by ipra_ring : Γ ⊢[PRAAx] monus one a+b+a ≐ (a+monus one a)+b).eqTrans
      (congrAdd exactOne.eqSymm (.eqRefl _))
  have start : Γ ⊢[PRAAx] PrimeRemainderHarmonicBound.twistedResidue d q x+on*a ≐
      on*(monus one a+b+a) := by
    change Γ ⊢[PRAAx] on*(monus one a+b)+on*a ≐ on*(monus one a+b+a)
    ipra_ring
  exact start.eqTrans ((congrMul (.eqRefl on) core).eqTrans (by ipra_ring))

/-- A signed quadratic bit on the residue-one fiber of the product
modulus. The unit bit guards the finite inverse selector. -/
def signedFiberWeight (positive : Bool) (g q d : PTm n) : PTm n :=
  eqb (gcd g (q*d)) one*
    (eqb (rem g q) (rem one q)*inst2 (if positive then quadP else quadM) g d)

theorem signed_fiber_nonunit (positive : Bool) (g q d : PTm n)
    (h : Γ ⊢[PRAAx] neg (gcd g (q*d) ≐ one)) :
    Γ ⊢[PRAAx] signedFiberWeight positive g q d ≐ zero :=
  (congrMul (eqb_of_ne h) (.eqRefl _)).eqTrans (zero_mul _)

theorem signed_fiber_le_one (positive : Bool) (g q d : PTm n) :
    Γ ⊢[PRAAx] le (signedFiberWeight positive g q d) one := by
  have P : Γ ⊢[PRAAx] le (inst2 quadP g d) one :=
    le_trans (le_congr (.eqRefl _) (qc_quad_split g d) (le_add_right _ _))
      (Common.eqb_le_one (gcd g d) one)
  have M : Γ ⊢[PRAAx] le (inst2 quadM g d) one :=
    le_trans (le_congr (.eqRefl _) (qc_quad_split g d) (le_add_left _ _))
      (Common.eqb_le_one (gcd g d) one)
  have picked : Γ ⊢[PRAAx] le (inst2 (if positive then quadP else quadM) g d) one := by
    cases positive
    · exact M
    · exact P
  exact le_congr (.eqRefl _) (by ipra_ring)
    (Common.mul_le_mul (Common.eqb_le_one (gcd g (q*d)) one)
      (Common.mul_le_mul (Common.eqb_le_one (rem g q) (rem one q)) picked))

/-- At the delta-selected index, the unit guard drops out of the
original quadratic progression coefficient. -/
theorem signed_fiber_at_residue (positive : Bool) (x q d : PTm n)
    (hx : Γ ⊢[PRAAx] le one x)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le one d) :
    let Q := q*d
    let g := rem x Q
    Γ ⊢[PRAAx] signedFiberWeight positive g q d ≐
      eqb (rem x q) (rem one q)*inst2 (if positive then quadP else quadM) x d := by
  intro Q g
  have hQ : Γ ⊢[PRAAx] le one Q :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hq hd)
  have hRem : Γ ⊢[PRAAx] gcd g Q ≐ gcd x Q := gcd_rem (Common.pos_of_one_le hQ) x
  refine (eq_or_ne (gcd x Q) one).orE ?_ ?_
  · have fields := quadratic_columns_at_product_residue (Γ := (gcd x Q ≐ one)::Γ) x q d hq.wk hd.wk
    have e : (gcd x Q ≐ one)::Γ ⊢[PRAAx] inst2 (if positive then quadP else quadM) g d ≐
        inst2 (if positive then quadP else quadM) x d := by
      cases positive
      · exact fields.andE₂.andE₂
      · exact fields.andE₂.andE₁
    exact (congrMul (eqb_of_eq (hRem.wk.eqTrans Prf.hyp0))
      (congrMul (Common.congrEqb fields.andE₁ (.eqRefl _)) e)).eqTrans (one_mul _)
  · let Δ := neg (gcd x Q ≐ one)::Γ
    have off : Δ ⊢[PRAAx] neg (gcd g Q ≐ one) := .impI (.impE Prf.hyp1 (hRem.eqSymm.wk.wk.eqTrans Prf.hyp0))
    have parts := quadratic_parts_nonunit x q d hx.wk hq.wk (Prf.hyp0 : Δ ⊢[PRAAx] neg (gcd x Q ≐ one))
    have rhs : Δ ⊢[PRAAx] (eqb (rem x q) (rem one q)*inst2 (if positive then quadP else quadM) x d) ≐ zero := by
      cases positive
      · exact parts.andE₂
      · exact parts.andE₁
    exact (signed_fiber_nonunit positive g q d off).eqTrans rhs.eqSymm

open GaussianRationalHorner (qmul qzero ofGaussian_represents)
open GaussianRationalMetric (bounded bounded_of_same_denominator)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalDistanceOrder (distance_radius_mono_same)
open GaussianCoefficientNameBounds (unit_positive bounded_radius_mono_one)
open GaussianRationalRoundedPower (multiply_distance_bound)

private theorem natural_bound (a : PTm n) : Γ ⊢[PRAAx] bounded (naturalPoint a) a one := by
  let z := ComplexLogarithmRemainder.code (ZT.ofNat a) (ZT.ofNat zero)
  have h : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq z ≐ a*a := by
    apply deriveNat
    simp only [z,ComplexLogarithmRemainder.normSq_code,ZT.toZ_ofNat,Q.mk_zero,map_zero,Q.mk_mul,map_mul]
    ring
  exact bounded_of_same_denominator (le_refl one) (ofGaussian_represents z one (le_refl one))
    (le_congr h.eqSymm (.eqRefl _) (le_refl _))

/-- The signed weight can be attached before approximation, including
all inactive inverse addresses. -/
theorem weighted_inverse_column (positive : Bool) (x g q d p s : PTm n)
    (hx : Γ ⊢[PRAAx] le one x)
    (hQ : Γ ⊢[PRAAx] le two (q*d))
    (hr : Γ ⊢[PRAAx] lt g (q*d))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision (q*d) s)) p) :
    let Q := q*d
    let w := naturalPoint (signedFiberWeight positive g q d)
    let C := succ (count Q)
    Γ ⊢[PRAAx] distanceBounded (qmul w (characterColumn Q p (x*inv g Q)))
      (qmul w (naturalPoint (C*eqb (rem x Q) g))) C (pw two s) := by
  intro Q w C
  refine (eq_or_ne (gcd g Q) one).orE ?_ ?_
  · let Δ := (gcd g Q ≐ one)::Γ
    have wB : Δ ⊢[PRAAx] bounded w one one :=
      bounded_radius_mono_one (signed_fiber_le_one positive g q d) (natural_bound _)
    exact multiply_distance_bound _ _ _ _ _ (unit_positive s) wB
      (inverse_column_against_delta x g Q p s hx.wk hQ.wk Prf.hyp0 hr.wk hp.wk)
  · let Δ := neg (gcd g Q ≐ one)::Γ
    have w0 : Δ ⊢[PRAAx] w ≐ qzero := by
      have n0 : Δ ⊢[PRAAx] w ≐ naturalPoint zero := by
        ipra_congr (naturalPoint (var 0) : PTm 1)
          with [signed_fiber_nonunit positive g q d Prf.hyp0] using [subst_naturalPoint]
      exact n0.eqTrans (by simp only [naturalPoint]; exact .eqRefl _)
    have zero (v : PTm n) : Δ ⊢[PRAAx] qmul w v ≐ qzero :=
      (qmul_congr w0 (.eqRefl _)).eqTrans (qmul_zero_left _)
    exact distance_congr (zero _).eqSymm (zero _).eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same (unit_positive s) (zero_le C) (distance_refl_zero qzero _ (unit_positive s)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTwistColumnGuards
