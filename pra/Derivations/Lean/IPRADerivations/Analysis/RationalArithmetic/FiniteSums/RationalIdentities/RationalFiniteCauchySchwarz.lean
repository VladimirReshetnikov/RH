import IPRADerivations.Analysis.Optimization.Convexity.Secants.RationalConvexSecants
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFiniteSum
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Probability.FiniteCauchySchwarz
import IPRADerivations.Probability.TowerCommonDen

/-! Finite weighted Cauchy–Schwarz for nonnegative rational rows. The
product denominator is computed from the original term codes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFiniteCauchySchwarz

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open GaussianRationalHorner (scalar_congr)
open GaussianRationalSyntheticBounds (natCode natCode_represents subst_natCode)
open LeanProofs.IPRA.Probability.FiniteCauchySchwarz (cauchy_schwarz inst2_wvB inst2_wv2B)
open LeanProofs.IPRA.Probability.TowerCommonDen (dvd_prod_term)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply represents subst_multiply subst_represents)
open RationalConvexSecants (add_natural_representation compare_same_from_natural multiply_natural_representation
  naturalNumerator nonnegative rescaled_representation scale)
open RationalFiniteSum (denominator denominatorBody denominatorBody_at denominator_positive sum sum_succ)
open RationalSupMetric (denominatorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem multiply_represents (a b u v D E : PTm n)
    (ha : Γ ⊢[PRAAx] represents a (ZT.ofNat u) D) (hb : Γ ⊢[PRAAx] represents b (ZT.ofNat v) E) :
    Γ ⊢[PRAAx] represents (multiply a b) (ZT.ofNat (u*v)) (D*E) := by
  refine scalar_congr (.eqRefl _) ?_ (.eqRefl _) (RationalRepresentations.represents_multiply _ _ _ _ _ _ ha hb)
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]

private theorem sum_represents (r a : PTm 2) (N x y D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      represents (inst2 r (var 0) (Syn.shift x)) (ZT.ofNat (inst2 a (var 0) (Syn.shift y))) (Syn.shift D))) :
    Γ ⊢[PRAAx] represents (sum r N x) (ZT.ofNat (ap2 (sumF a) N y)) D := by
  ipra_induct_upto N (by trivial) using [subst_represents, RationalFiniteSum.subst_sum, ZT.subst_ofNat, subst_ap2]
  · have zeroRep : Γ ⊢[PRAAx] represents (RationalIntegerNormalization.integerCode (ZT.natLit 0)) (ZT.ofNat zero) D := by
      have e := RationalIntegerNormalization.normalize_preserves_value (Γ := Γ) (ZT.ofNat zero) D hD
      have norm := RationalIntegerNormalization.normalize_integer (ZT.ofNat zero) (ZT.natLit 0) D hD (by ipra_lc)
      exact scalar_congr norm (by ipra_lc) (.eqRefl _) e
    exact scalar_congr (RationalFiniteSum.sum_zero r x).eqSymm
      (by
        apply ZT.derive
        simpa only [ZT.toZ_ofNat] using natEq (sum_zero a y).eqSymm) (.eqRefl _) zeroRep
  ·
    refine scalar_congr (a := ZT.ofNat (ap2 (sumF a) (var 0) (Syn.shift y) + inst2 a (var 0) (Syn.shift y)))
      (RationalFiniteSum.sum_succ r (var 0) _).eqSymm ?_ (.eqRefl _) ?_
    · apply ZT.derive
      simpa only [ZT.toZ_ofNat] using natEq (sum_succ' a (var 0) (Syn.shift y)).eqSymm
    · exact add_natural_representation _ _ _ _ _ (Order.shift_one_le hD).wk.wk Prf.hyp1
        (Prf.impE rows.allOpen.wk.wk Prf.hyp0)

private def packedWeight (w : PTm 2) : PTm 2 := inst2 w (var 0) (fstT (var 1))

private def scaledBody (r : PTm 2) : PTm 2 :=
  let c := inst2 r (var 0) (fstT (var 1))
  naturalNumerator c * quo (sndT (var 1)) (denominatorOf c)

private theorem packed_weight_at (w : PTm 2) (i x D : PTm n) :
    Γ ⊢[PRAAx] inst2 (packedWeight w) i (pairT x D) ≐ inst2 w i x := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT x D] (inst2 w (var 0) (fstT (var 1))) ≐ inst2 w i x
  simp only [subst_inst2, subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 w (.eqRefl _) (fst_pair _ _)

private theorem subst_naturalNumerator {m : ℕ} (σ : Fin n → PTm m) (c : PTm n) :
    Syn.subst σ (naturalNumerator c) = naturalNumerator (Syn.subst σ c) := by
  simp [naturalNumerator, RationalSupMetric.numeratorOf]

private theorem scaled_at (r : PTm 2) (i x D : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaledBody r) i (pairT x D) ≐
      naturalNumerator (inst2 r i x) * quo D (denominatorOf (inst2 r i x)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT x D] (scaledBody r) ≐ _
  simp only [scaledBody, subst_naturalNumerator, subst_inst2, subst_denominatorOf,
    PTm.subst_mul, subst_ap2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_rw [fst_pair, snd_pair]

private theorem scaled_represents (r : PTm 2) (N i x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hr : Γ ⊢[PRAAx] nonnegative (inst2 r i x)) :
    Γ ⊢[PRAAx] represents (inst2 r i x)
      (ZT.ofNat (inst2 (scaledBody r) i (pairT x (denominator r N x)))) (denominator r N x) := by
  let D := denominator r N x
  let c := inst2 r i x
  have div : Γ ⊢[PRAAx] dvd (denominatorOf c) D := by
    have positive : Γ.map Fm.shift ⊢[PRAAx]
        inst2 (denominatorBody r) (var 0) (Syn.shift x) ≐
          succ (pred (inst2 (denominatorBody r) (var 0) (Syn.shift x))) := by
      rw [denominatorBody_at]
      exact RationalIntegerNormalization.positive_form (RationalArgmin.denominator_positive _)
    simpa only [D, c, denominator, RationalFiniteSum.term, denominatorBody_at,
      DiophantineNumberTheory.MinkowskiContentSum.denominator] using dvd_prod_term (denominatorBody r) positive hi
  have den := eq_of_dvd' (RationalIntegerNormalization.positive_form (RationalArgmin.denominator_positive c)) div
  refine scalar_congr (.eqRefl _) ?_ (.eqRefl _)
    (rescaled_representation c (quo D (denominatorOf c)) D hr den.eqSymm)
  apply ZT.derive
  simpa only [ZT.toZ_ofNat] using natEq (scaled_at r i x D).eqSymm

/-- The weighted first and second finite rational moment bodies. -/
def weightedBody (w r : PTm 2) : PTm 2 := scale w r

def weightedSquareBody (w r : PTm 2) : PTm 2 := scale w (multiply r r)

theorem weighted_at (w r : PTm 2) (i x : PTm n) :
    inst2 (weightedBody w r) i x = scale (inst2 w i x) (inst2 r i x) := by
  simp [weightedBody, scale, inst2, subst_multiply, subst_natCode]

theorem weighted_square_at (w r : PTm 2) (i x : PTm n) :
    inst2 (weightedSquareBody w r) i x = scale (inst2 w i x) (multiply (inst2 r i x) (inst2 r i x)) := by
  simp [weightedSquareBody, scale, inst2, subst_multiply, subst_natCode]

def nonnegativeRows (r : PTm 2) (N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ nonnegative (inst2 r (var 0) (Syn.shift x)))

/-- The actual first moment squared is bounded by the natural weight sum
multiplied by the actual second moment. -/
theorem weighted_cauchy_schwarz (w r : PTm 2) (N x : PTm n)
    (rows : Γ ⊢[PRAAx] nonnegativeRows r N x) :
    Γ ⊢[PRAAx] rationalLE (multiply (sum (weightedBody w r) N x) (sum (weightedBody w r) N x))
      (scale (ap2 (sumF w) N x) (sum (weightedSquareBody w r) N x)) := by
  let D := denominator r N x
  let w' := packedWeight w
  let v := scaledBody r
  let y := pairT x D
  let a := sum (weightedBody w r) N x
  let b := sum (weightedSquareBody w r) N x
  let A := ap2 (sumF (Probability.FiniteCauchySchwarz.wvB w' v)) N y
  let B := ap2 (sumF (Probability.FiniteCauchySchwarz.wv2B w' v)) N y
  let W := ap2 (sumF w) N x
  have hD : Γ ⊢[PRAAx] le one D := denominator_positive r N x
  have count : Γ ⊢[PRAAx] ap2 (sumF w') N y ≐ W :=
    sum_congr_bounded _ _ _ _ _ (.allI (.impI (by
      simp only [y, Syn.shift, subst_pairT, D, RationalFiniteSum.subst_denominator]
      exact packed_weight_at w _ _ _)))
  have first : Γ ⊢[PRAAx] represents a (ZT.ofNat A) D := by
    refine sum_represents _ _ _ _ _ _ hD (.allI (.impI ?_))
    simp only [weighted_at, inst2_wvB, y, Syn.shift, subst_pairT, D, RationalFiniteSum.subst_denominator]
    have h := scaled_represents r (Syn.shift N) (var 0) (Syn.shift x) Prf.hyp0
      (Prf.impE rows.allOpen.wk Prf.hyp0)
    have rep := multiply_natural_representation (inst2 w (var 0) (Syn.shift x)) _ _ _ h
    refine scalar_congr (.eqRefl _) ?_ (.eqRefl _) rep
    apply ZT.derive
    simp only [ZT.toZ_ofNat]
    exact natEq (congrMul (packed_weight_at w _ _ _).eqSymm (.eqRefl _))
  have hDD := Common.one_le_mul _ _ hD hD
  have second : Γ ⊢[PRAAx] represents b (ZT.ofNat B) (D*D) := by
    refine sum_represents _ _ _ _ _ _ hDD (.allI (.impI ?_))
    simp only [weighted_square_at, inst2_wv2B, y, Syn.shift, subst_pairT, D, RationalFiniteSum.subst_denominator, PTm.subst_mul]
    have h := scaled_represents r (Syn.shift N) (var 0) (Syn.shift x) Prf.hyp0
      (Prf.impE rows.allOpen.wk Prf.hyp0)
    have rep := multiply_natural_representation (inst2 w (var 0) (Syn.shift x)) _ _ _
      (multiply_represents _ _ _ _ _ _ h h)
    refine scalar_congr (.eqRefl _) ?_ (.eqRefl _) rep
    apply ZT.derive
    simp only [ZT.toZ_ofNat]
    exact natEq (congrMul (packed_weight_at w _ _ _).eqSymm (.eqRefl _))
  exact compare_same_from_natural _ _ _ _ (D*D) hDD (multiply_represents _ _ _ _ _ _ first first)
    (multiply_natural_representation _ _ _ _ second)
    (le_congr (.eqRefl _) (congrMul count (.eqRefl _)) (cauchy_schwarz w' v N y))

#print axioms weighted_cauchy_schwarz

end LeanProofs.IPRA.Analysis.RationalFiniteCauchySchwarz
