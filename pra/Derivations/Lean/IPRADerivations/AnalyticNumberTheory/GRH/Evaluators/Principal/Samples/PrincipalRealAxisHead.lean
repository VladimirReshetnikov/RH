import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterIntegralAnchor
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCommonRowError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedHarmonicCommonScale
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue

/-! The original principal Dirichlet prefix on the real axis is a
nonnegative dyadic fraction. Its first summand is exactly one, even at
rational real parts and with a noncanonical presentation of the zero ordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealAxisHead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack subst_pack projections projections_pack)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open ComplexLogarithmRemainder (oneCode zeroCode scale)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_multiply radius_congr)
open GaussianRationalHorner (qmul qzero ofGaussian_canonical ofGaussian_represents canonical_unique
  represents_congr zero_represents)
open GaussianRationalSyntheticDivision (qone qzero_canonical qmul_congr qmul_zero_right)
open GaussianRootAlgebra (equal_of_values re_neg im_neg re_one im_one re_zero im_zero re_scale im_scale)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalPolynomialExponential (scalarBody)
open ComplexQuarticVariation (weight weightedPhase)
open PrincipalTaylorCommonHead (unitTable unitSample unit_table_at subst_unitTable)
open PrincipalTaylorCommonRowError (rawHead)
open CorrectedCharacterScheduledTail (tableData subst_tableData body_at)
open RetainedHarmonicCommonScale (radiusBody radius_body_at sum_at_common_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The phase of a real query is exactly one for any positive encoding denominator. -/
theorem phase_one (p N tp tn den : PTm n) (hd : Γ ⊢[PRAAx] le one den) (h : Γ ⊢[PRAAx] tp ≐ tn) :
    Γ ⊢[PRAAx] ComplexPhase.sample p N tp tn den ≐ qone := by
  let I := GaussianRadiusExponentialName.index (ComplexPhase.radius N tp tn den) p
  let p' := GaussianRadiusExponentialName.inputPrecision (ComplexPhase.radius N tp tn den) p
  let H := ComplexPhase.logSample (ComplexPhase.logClock p' N tp tn den) N
  have val : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.neg (ComplexPhase.numerator tp tn)) zeroCode := by
    apply equal_of_values
    · simp only [re_neg,ComplexPhase.numerator,ComplexLogarithmRemainder.eval_re_code,re_zero,ZT.toZ_ofNat]
      try ipra_simps
      ring
    · rw [im_neg,im_zero]
      unfold ComplexPhase.numerator
      rw [ComplexLogarithmRemainder.eval_im_code]
      simp only [ZT.toZ]
      try ipra_simps
      linear_combination -natEq h
  have cz : Γ ⊢[PRAAx] ComplexPhase.coefficient tp tn den ≐ qzero :=
    canonical_unique _ _ _ den (GaussianRationalMetric.qnegative_canonical _) qzero_canonical hd
      (represents_congr (.eqRefl _) val (.eqRefl _) (ComplexPhase.coefficient_represents tp tn den hd)) (zero_represents den)
  have recode : Γ ⊢[PRAAx] GaussianFastValueCut.recode (qzero : PTm n) ≐ qzero :=
    canonical_unique _ _ _ _ (GaussianFastValueCut.recode_canonical _) qzero_canonical
      (GaussianRationalL1.raw_den_positive qzero) (GaussianFastValueCut.recode_represents qzero) (GaussianRationalL1.raw_represents qzero)
  have z := (GaussianNameArithmetic.recode_congr ((qmul_congr (.eqRefl H) cz).eqTrans (qmul_zero_right H))).eqTrans recode
  exact (ComplexPhase.sample_finite p N tp tn den).eqTrans
    ((GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl (succ I)) z).eqTrans
      (GaussianGammaCanonicalTailExponential.scalar_zero_point I))

theorem real_weight (K p a b tp tn den N : PTm n) (hd : Γ ⊢[PRAAx] le one den) (h : Γ ⊢[PRAAx] tp ≐ tn) :
    Γ ⊢[PRAAx] weightedPhase K p a b tp tn den N ≐ radiusPoint (rootWeight K a b N) (unit K) := by
  let W := rootWeight K a b N
  have hD := unit_positive (Γ := Γ) K
  have val : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (scale W oneCode) (radiusNumerator W) := by
    apply equal_of_values
    · simp only [radiusNumerator,re_scale,re_one,ComplexLogarithmRemainder.eval_re_code,ZT.toZ_ofNat]
      try ipra_simps
      ring
    · simp only [radiusNumerator,im_scale,im_one,ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat]
      try ipra_simps
      ring
  have e : Γ ⊢[PRAAx] weight K a b N ≐ radiusPoint W (unit K) :=
    canonical_unique _ _ _ _ (ofGaussian_canonical _ _ hD) (ofGaussian_canonical _ _ hD) hD
      (represents_congr (.eqRefl _) val (.eqRefl _) (ofGaussian_represents _ _ hD)) (radius_represents W (unit K) hD)
  exact (qmul_congr (.eqRefl _) (phase_one p N tp tn den hd h)).eqTrans
    ((GaussianReciprocalHorner.qmul_one_right _ (ofGaussian_canonical _ _ hD)).eqTrans e)

private def field (k : Fin 4) (x : PTm n) : PTm n := at1 (projections 4 k) x

private theorem subst_field {r : ℕ} (k : Fin 4) (σ : Fin n → PTm r) (x : PTm n) :
    Syn.subst σ (field k x) = field k (Syn.subst σ x) := at1_subst _ _ _

private def body : PTm 2 :=
  let i := succ (var 0 : PTm 2)
  let x := var 1
  eqb (gcd i (field 0 x)) one * rootWeight (field 1 x) (field 2 x) (field 3 x) i
private def data (q K a b : PTm n) : PTm n := pack ![q,K,a,b]
ipra_subst data [subst_pack]

def mass (q K a b H : PTm n) : PTm n := ap2 (sumF body) H (data q K a b)

ipra_subst mass [subst_ap2,subst_data]

private theorem body_read (q K a b i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (data q K a b) ≐ eqb (gcd (succ i) q) one * rootWeight K a b (succ i) := by
  let x := data q K a b
  let xs : Fin 4 → PTm n := ![q,K,a,b]
  have get (k : Fin 4) : Γ ⊢[PRAAx] field k x ≐ xs k := projections_pack xs k
  have bits := Common.congrEqb (congrGcd (.eqRefl (succ i)) (get 0)) (.eqRefl one)
  have w : Γ ⊢[PRAAx] rootWeight (field 1 x) (field 2 x) (field 3 x) (succ i) ≐ rootWeight (xs 1) (xs 2) (xs 3) (succ i) := by
    ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [get 1,get 2,get 3,.eqRefl _] using [subst_rootWeight]
  simp [xs] at bits w
  simpa only [x,body,inst2,subst_rootWeight,SievePairSum.subst_gcd',PTm.subst_mul,subst_eqb,
    subst_field,PTm.subst_succ,one,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using congrMul bits w

theorem mass_zero (q K a b : PTm n) : Γ ⊢[PRAAx] mass q K a b zero ≐ zero :=
  sum_zero body (data q K a b)

theorem mass_succ (q K a b H : PTm n) :
    Γ ⊢[PRAAx] mass q K a b (succ H) ≐ mass q K a b H+
      eqb (gcd (succ H) q) one*rootWeight K a b (succ H) :=
  (sum_succ body H (data q K a b)).eqTrans (congrAdd (.eqRefl _) (body_read q K a b H))

theorem one_le_head (q K a b H : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] le (unit K) (mass q K a b H) := by
  have bit := eqb_of_eq (PowerResidue.gcd_one_left (Γ := Γ) q)
  have first := (body_read (Γ := Γ) q K a b zero).eqTrans ((congrMul bit (rw_one K a b)).eqTrans (one_mul _))
  exact le_congr first (.eqRefl _) (sum_term_le body (x := data q K a b) (i := zero) hH)

theorem raw_head (q K p a b tp tn den H : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] le one den) (h : Γ ⊢[PRAAx] tp ≐ tn) :
    Γ ⊢[PRAAx] rawHead H q K p a b tp tn den ≐ radiusPoint (mass q K a b H) (unit K) := by
  let x := tableData (unitTable q) q K p a b tp tn den
  let y := pairT (unit K) (data q K a b)
  refine (GaussianRationalFiniteSum.sum_congr_bounded CorrectedCharacterWeightedTail.body (radiusBody body)
    H x y (.allI (.impI ?_))).eqTrans (sum_at_common_scale body H (unit K) _ (unit_positive K))
  let s (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let Δ := lt i (s H) :: Γ.map Fm.shift
  have he : Δ ⊢[PRAAx] s tp ≐ s tn := h.shift.wk
  have unitRow := unit_table_at (Γ := Δ) (s q) (succ i) (Common.pos_of_one_le (Order.shift_one_le hq).wk)
  have wt := real_weight (s K) (s p) (s a) (s b) (s tp) (s tn) (s den) (succ i) (Order.shift_one_le hd).wk he
  have r := (radius_multiply (Γ := Δ) (eqb (gcd (succ i) (s q)) one) one
    (rootWeight (s K) (s a) (s b) (succ i)) (unit (s K)) (le_refl one) (unit_positive _)).eqTrans
      (radius_congr (body_read (s q) (s K) (s a) (s b) i).eqSymm (one_mul _))
  have lhs := (body_at (Γ := Δ) (unitTable (s q)) (s q) (s K) (s p) (s a) (s b) (s tp) (s tn) (s den) i).eqTrans
    ((qmul_congr unitRow wt).eqTrans r)
  have rhs := radius_body_at (Γ := Δ) body (unit (s K)) (data (s q) (s K) (s a) (s b)) i
  simpa only [Δ,x,y,i,s,Syn.shift,subst_pairT,subst_data,subst_unitTable,subst_tableData,subst_unit] using lhs.eqTrans rhs.eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealAxisHead
