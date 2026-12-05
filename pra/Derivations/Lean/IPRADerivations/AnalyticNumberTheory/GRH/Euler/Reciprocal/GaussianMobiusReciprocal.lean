import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedHarmonicCommonScale
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightPrimePowerConvolution
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCommonClock
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.MobiusBounds

/-! Signed finite Dirichlet inversion for sampled Gaussian rows. A pair-product
estimate is needed only at positive divisors. The cumulative error is at most
twice the number of indices times the pair error; the actual Möbius masks
have absolute value at most one. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianMobiusReciprocal

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusBounds (GP GN G_at cancel_gen)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN mu_parts_le_one)
open LeanProofs.IPRA.AnalyticNumberTheory.DivisorCases (divisor_orE)
open LeanProofs.IPRA.Signum (sg)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_congr radius_bounded subst_radiusPoint)
open GaussianRationalHorner (qmul qadd qzero canonical_unique ofGaussian_canonical zero_represents)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qzero_canonical qmul_zero_left)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same distance_symmetric distance_triangle_same)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open RetainedHarmonicCommonScale (radiusBody radius_body_at sum_at_common_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Use a natural part so that no signed subtraction is truncated. -/
def mask (pos : Bool) : PTm 2 := if pos then GP else GN

private def part (pos : Bool) (B d : PTm n) : PTm n := if pos then muP B d else muN B d

private theorem mask_at (pos : Bool) (B m d : PTm n) :
    Γ ⊢[PRAAx] inst2 (mask pos) d (pairT B m) ≐
      (sg d * eqb (rem m d) zero) * part pos B d := by
  cases pos
  · exact (G_at d B m).andE₂
  · exact (G_at d B m).andE₁

private theorem mask_bound (pos : Bool) (B m d : PTm n) :
    Γ ⊢[PRAAx] le (inst2 (mask pos) d (pairT B m)) one := by
  have hp : Γ ⊢[PRAAx] le (part pos B d) one := by
    cases pos
    · exact le_trans (le_add_left _ _) (mu_parts_le_one B d)
    · exact le_trans (le_add_right _ _) (mu_parts_le_one B d)
  have bits : Γ ⊢[PRAAx] le (sg d*eqb (rem m d) zero) one :=
    le_congr (.eqRefl _) (one_mul one) (le_trans (mul_le_mul_right _ (Common.sg_le_one _)) (mul_le_mul_left _ (Common.eqb_le_one _ _)))
  exact le_congr (mask_at pos B m d).eqSymm (one_mul one) (le_trans (mul_le_mul_right _ bits) (mul_le_mul_left _ hp))

def factor (pos : Bool) (B m d : PTm n) : PTm n :=
  radiusPoint (inst2 (mask pos) d (pairT B m)) one

ipra_subst factor [subst_radiusPoint,subst_inst2,subst_pairT,one,PTm.subst_succ,PTm.subst_zero]

/-- Weight a pair of rows before any regrouping by their product. -/
def pairTerm (pos : Bool) (w : PTm 2) (x B m d : PTm n) : PTm n :=
  qmul (factor pos B m d) (qmul (inst2 w d x) (inst2 w (quo m d) x))

ipra_subst pairTerm [GaussianRationalHorner.subst_qmul,subst_factor,subst_inst2,subst_ap2]

private def pairBody (pos : Bool) (w : PTm 2) : PTm 2 :=
  let t : PTm 2 := var 1
  pairTerm pos w (fstT t) (fstT (sndT t)) (sndT (sndT t)) (var 0)

private theorem pair_body_at (pos : Bool) (w : PTm 2) (x B m d : PTm n) :
    Γ ⊢[PRAAx] inst2 (pairBody pos w) d (pairT x (pairT B m)) ≐ pairTerm pos w x B m d := by
  let t := pairT x (pairT B m)
  have p : Γ ⊢[PRAAx] sndT t ≐ pairT B m := snd_pair _ _
  have b := (congrFst p).eqTrans (fst_pair B m)
  have k := (congrSnd p).eqTrans (snd_pair B m)
  simp only [pairBody,inst2,subst_pairTerm,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (pairTerm pos w (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair x (pairT B m),b,k,.eqRefl d]

/-- Sum the actual pair terms over `0 ≤ d < K`. -/
def convolution (pos : Bool) (w : PTm 2) (x B m K : PTm n) : PTm n :=
  sum (pairBody pos w) K (pairT x (pairT B m))

/-- The object pair estimate only asks about positive divisors of `m`. -/
def productsClose (w : PTm 2) (x m K E D : PTm n) : Fm PTm n :=
  let d : PTm (n+1) := var 0
  let k := Syn.shift m
  let s := Syn.shift x
  .all (lt d (Syn.shift K) ⟶ ((d ≐ succ (pred d)) ⋏ (rem k d ≐ zero)) ⟶
    distanceBounded (qmul (inst2 w d s) (inst2 w (quo k d) s)) (inst2 w k s)
      (Syn.shift E) (Syn.shift D))

private theorem pair_close (pos : Bool) (w : PTm 2) (x B m d E D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (h : (rem m d ≐ zero) :: (d ≐ succ (pred d)) :: Γ ⊢[PRAAx]
      distanceBounded (qmul (inst2 w d x) (inst2 w (quo m d) x)) (inst2 w m x) E D) :
    Γ ⊢[PRAAx] distanceBounded (pairTerm pos w x B m d) (qmul (inst2 w m x) (factor pos B m d)) E D := by
  let A := factor pos B m d
  let T := inst2 w m x
  refine divisor_orE (d := d) (N := m) ?_ ?_
  · let Δ := (sg d*eqb (rem m d) zero ≐ zero) :: Γ
    have e : Δ ⊢[PRAAx] inst2 (mask pos) d (pairT B m) ≐ zero :=
      (mask_at pos B m d).eqTrans ((congrMul (Prf.hyp0 : Δ ⊢[PRAAx] _) (.eqRefl _)).eqTrans (zero_mul _))
    have az : Δ ⊢[PRAAx] A ≐ qzero := (radius_congr e (.eqRefl one)).eqTrans
      (canonical_unique _ _ (radiusNumerator zero) one (ofGaussian_canonical _ _ (le_refl one))
        qzero_canonical (le_refl one) (radius_represents zero one (le_refl one)) (zero_represents one))
    have l := (qmul_congr az (.eqRefl (qmul (inst2 w d x) (inst2 w (quo m d) x)))).eqTrans (qmul_zero_left _)
    have r := (GaussianRationalPowerAlgebra.qmul_commutative T A).eqTrans
      ((qmul_congr az (.eqRefl T)).eqTrans (qmul_zero_left T))
    exact distance_congr l.eqSymm r.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hD.wk (zero_le E) (distance_refl_zero qzero D hD.wk))
  · have bound := GaussianCoefficientNameBounds.bounded_radius_mono_one (mask_bound (Γ := (rem m d ≐ zero) :: (d ≐ succ (pred d)) :: Γ) pos B m d)
      (radius_bounded (inst2 (mask pos) d (pairT B m)) one (le_refl one))
    exact distance_congr (.eqRefl _) (GaussianRationalPowerAlgebra.qmul_commutative A T)
      (one_mul E) (.eqRefl _) (GaussianRationalRoundedPower.distance_mul_left_one hD.wk.wk bound h)

private theorem estimate (pos : Bool) (w : PTm 2) (x B m K E D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] productsClose w x m K E D) :
    Γ ⊢[PRAAx] distanceBounded (convolution pos w x B m K)
      (qmul (inst2 w m x) (radiusPoint (ap2 (sumF (mask pos)) K (pairT B m)) one)) (K*E) D := by
  let g := radiusBody (mask pos)
  let y := pairT one (pairT B m)
  let z := inst2 w m x
  have rows : Γ ⊢[PRAAx] termsDistance (pairBody pos w) (multiplyBody g) K (pairT x (pairT B m)) (pairT z y) E D := by
    refine .allI (.impI ?_)
    let d : PTm (n+1) := var 0
    let sh (t : PTm n) := Syn.shift t
    let Δ := lt d (sh K) :: Γ.map Fm.shift
    let Δ' := (rem (sh m) d ≐ zero) :: (d ≐ succ (pred d)) :: Δ
    have atDiv := Prf.impE (Prf.impE h.allOpen.wk Prf.hyp0).wk.wk
      (Prf.andI (Prf.hyp1 : Δ' ⊢[PRAAx] d ≐ succ (pred d)) Prf.hyp0)
    have near := pair_close pos w (sh x) (sh B) (sh m) d (sh E) (sh D) (Order.shift_one_le hD).wk atDiv
    have l := pair_body_at (Γ := Δ) pos w (sh x) (sh B) (sh m) d
    have r := (multiply_body_at (Γ := Δ) g (inst2 w (sh m) (sh x)) d (pairT one (pairT (sh B) (sh m)))).eqTrans
      (qmul_congr (.eqRefl _) (radius_body_at (mask pos) one (pairT (sh B) (sh m)) d))
    simpa only [Δ,z,y,g,sh,d,Syn.shift,subst_pairT,subst_inst2,one,PTm.subst_succ,PTm.subst_zero] using
      distance_congr l.eqSymm r.eqSymm (.eqRefl _) (.eqRefl _) near
  have r := (sum_multiply (Γ := Γ) g z K y).eqTrans
    (qmul_congr (.eqRefl _) (sum_at_common_scale (mask pos) K one (pairT B m) (le_refl one)))
  exact distance_congr (.eqRefl _) r (.eqRefl _) (.eqRefl _) (sum_distance _ _ _ _ _ _ _ hD rows)

/-- Approximate Dirichlet inversion at every coefficient, including index one.
Both sides contain the original sampled pair products and their positive or
negative Möbius masks. -/
theorem coefficient_estimate (w : PTm 2) (x B m K E D : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hB : Γ ⊢[PRAAx] le (succ m) B)
    (hK : Γ ⊢[PRAAx] le (succ m) K) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] productsClose w x m K E D) :
    Γ ⊢[PRAAx] distanceBounded (convolution true w x B m K)
      (qadd (convolution false w x B m K) (qmul (inst2 w m x) (radiusPoint (eqb m one) one)))
      (K*E+K*E) D := by
  let z := inst2 w m x
  let N := radiusPoint (ap2 (sumF GN) K (pairT B m)) one
  let δ := radiusPoint (eqb m one) one
  have pos := estimate true w x B m K E D hD h
  have negPart := estimate false w x B m K E D hD h
  have split := (radius_congr (cancel_gen (Common.pos_of_one_le hm) hB hK) (.eqRefl one)).eqTrans
    (GaussianEulerIncompleteFactorialDenominator.radius_add_same _ _ one (le_refl one)).eqSymm
  have eq := (qmul_congr (.eqRefl z) split).eqTrans (GaussianRationalCoefficientScaling.qmul_add z N δ)
  have back := distance_symmetric _ _ _ _ hD negPart
  have shift := PrincipalTaylorCommonClock.add_distances hD back (distance_refl_zero (qmul z δ) D hD)
  exact distance_triangle_same _ _ _ _ _ _ hD
    (distance_congr (.eqRefl _) eq (.eqRefl _) (.eqRefl _) pos)
    (distance_congr (.eqRefl _) (.eqRefl _) (add_zero _) (.eqRefl _) shift)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianMobiusReciprocal
