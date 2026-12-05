import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.GaussianMobiusHyperbola

/-! The positive and negative finite Möbius products differ by the
original unit row, with an explicit accumulated pair-product error. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianMobiusCutoffInverse

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qadd qzero qmul_canonical subst_qmul canonical_unique ofGaussian_canonical zero_represents)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qzero_canonical qzero_add qmul_zero_left)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_congr radius_one subst_radiusPoint)
open GaussianRationalFiniteSum (sum addBody inst2_addBody sum_add)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianMobiusHyperbola (coefficientBody coefficient_body_at plain weighted convolution_as_hyperbola)
open GaussianMobiusReciprocal (productsClose coefficient_estimate)
open RetainedGaussianDirichletHyperbola (factorBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A product accuracy promise for every positive coefficient in [1,X]. -/
def paid (w : PTm 2) (x X E D : PTm n) : Fm PTm n :=
  let i : PTm (n+1) := var 0
  .all (lt i (Syn.shift X) ⟶ productsClose w (Syn.shift x) (succ i) (succ (succ i)) (Syn.shift E) (Syn.shift D))

private def delta (w : PTm 2) : PTm 2 :=
  let j := succ (var 0)
  qmul (inst2 w j (sndT (var 1))) (radiusPoint (eqb j one) one)

private theorem delta_at (w : PTm 2) (x B i : PTm n) :
    Γ ⊢[PRAAx] inst2 (delta w) i (pairT B x) ≐ qmul (inst2 w (succ i) x) (radiusPoint (eqb (succ i) one) one) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT B x] (delta w) ≐ _
  simp only [delta,subst_qmul,subst_inst2,subst_radiusPoint,subst_eqb,subst_sndT,one,PTm.subst_succ,PTm.subst_zero,
    Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
  exact qmul_congr (congrInst2 w (.eqRefl _) (snd_pair B x)) (.eqRefl _)

private theorem delta_prefix (w : PTm 2) (x B X : PTm n) (hX : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] sum (delta w) X (pairT B x) ≐ qmul (inst2 w one x) qone := by
  have hz : Γ ⊢[PRAAx] RetainedGaussianZeroTail.zeroTail (delta w) one X (pairT B x) := by
    refine .allI (.impI (.impI ?_))
    simp only [Syn.shift,subst_pairT,one,PTm.subst_succ,PTm.subst_zero]
    let i : PTm (n+1) := var 0
    let Δ := le one i :: lt i (Syn.shift X) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] le one i := Prf.hyp0
    have hn : Δ ⊢[PRAAx] neg (succ i ≐ one) :=
      .impI (.impE (Common.ne_of_lt (Common.lt_succ_of_le hi)).wk Prf.hyp0.eqSymm)
    have eq := (radius_congr (eqb_of_ne hn) (.eqRefl one)).eqTrans
      (canonical_unique _ _ (radiusNumerator zero) one (ofGaussian_canonical _ _ (le_refl one))
        qzero_canonical (le_refl one) (radius_represents zero one (le_refl one)) (zero_represents one))
    let a := inst2 w (succ i) (Syn.shift x)
    exact (delta_at (Γ := Δ) w (Syn.shift x) (Syn.shift B) i).eqTrans
      ((qmul_congr (.eqRefl a) eq).eqTrans ((GaussianRationalPowerAlgebra.qmul_commutative a qzero).eqTrans (qmul_zero_left a)))
  have trim := RetainedGaussianZeroTail.sum_without_zero_tail (delta w) one X (pairT B x) hX hz
  have h := (delta_at (Γ := Γ) w x B zero).eqTrans (qmul_congr (.eqRefl (inst2 w one x))
    ((radius_congr (eqb_of_eq (.eqRefl one)) (.eqRefl one)).eqTrans radius_one))
  exact trim.eqTrans ((GaussianRationalFiniteSum.sum_succ (delta w) zero (pairT B x)).eqTrans
    ((qadd_congr (GaussianRationalFiniteSum.sum_zero (delta w) (pairT B x)) h).eqTrans
      (qzero_add _ (qmul_canonical _ _))))

def hyperbola (pos : Bool) (w : PTm 2) (x B X : PTm n) : PTm n :=
  sum (factorBody (weighted pos w) (plain w)) X (pairT X (pairT B x))

/-- The finite sign-split reciprocal has a quadratic accumulated error.
The unit row appears literally once at m=1. -/
theorem cutoff_inverse (w : PTm 2) (x B X E D : PTm n)
    (hX : Γ ⊢[PRAAx] le one X) (hB : Γ ⊢[PRAAx] le (succ X) B) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] paid w x X E D) :
    Γ ⊢[PRAAx] distanceBounded (hyperbola true w x B X)
      (qadd (hyperbola false w x B X) (qmul (inst2 w one x) qone))
      (X*(succ X*E+succ X*E)) D := by
  let z := pairT B x
  let A := succ X*E+succ X*E
  let f := coefficientBody true w
  let g := coefficientBody false w
  have rows : Γ ⊢[PRAAx] termsDistance f (GaussianRationalFiniteSum.addBody g (delta w)) X z z A D := by
    refine .allI (.impI ?_)
    simp only [f,g,z,A,Syn.shift,subst_pairT,PTm.subst_succ,PTm.subst_add,PTm.subst_mul,GaussianRationalFiniteSum.inst2_addBody]
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh X) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i (sh X) := Prf.hyp0
    have span := Common.succ_le_succ hi
    have fac : Δ ⊢[PRAAx] le (succ (sh X)) (sh B) := by
      simpa only [sh,Syn.shift,PTm.subst_succ] using (Order.shift_le hB).wk
    have supplied := h.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh X))
    have hden : Δ ⊢[PRAAx] le one (sh D) := (Order.shift_one_le hD).wk
    have coeff := coefficient_estimate w (sh x) (sh B) (succ i) (succ (succ i)) (sh E) (sh D)
      (Common.one_le_succ i) (le_trans span fac) (le_refl _) hden supplied
    have cap := mul_le_mul_right (sh E) span
    exact distance_radius_mono_same hden (add_le_add₂ cap cap)
      (distance_congr (coefficient_body_at true w (sh x) (sh B) i).eqSymm
        (qadd_congr (coefficient_body_at false w (sh x) (sh B) i).eqSymm (delta_at w (sh x) (sh B) i).eqSymm)
        (.eqRefl _) (.eqRefl _) coeff)
  have near := sum_distance f (GaussianRationalFiniteSum.addBody g (delta w)) X z z A D hD rows
  exact distance_congr (convolution_as_hyperbola true w x B X)
    ((GaussianRationalFiniteSum.sum_add g (delta w) X z).eqTrans
      (qadd_congr (convolution_as_hyperbola false w x B X) (delta_prefix w x B X hX))) (.eqRefl _) (.eqRefl _) near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianMobiusCutoffInverse
