import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainClassFold
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainClassKernel

/-! The three class-gain folds read the native smoothed remainder
numerators at their individual factorial denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainClassSmooth

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainClassFold (body body_at weighted)
open TerminalGainSmoothing (kernel)
open TerminalOriginalPrimeGainSum (classOneMask)
open PrimeRemainderHarmonicBound (SmoothingData smoothedBody smoothedNumerator smoothed_body_formula twistedResidue)
open PrimeRemainderPlaceWeights (offWeight subst_offWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def smoothing (restrict near : Bool) (s : SourceData) (M L : PTm 1) : SmoothingData where
  twist := s.twist
  modulus := if restrict then s.modulus else one
  cutoff := if near then s.near else s.far
  mesh := M
  horizon := L

private theorem rem_one (j : PTm n) : Γ ⊢[PRAAx] rem j one ≐ zero :=
  le_antisymm (Common.le_of_lt_succ (div_mod_at (x := j) (.eqRefl one)).andE₂) (zero_le _)

private theorem class_at_one (j : PTm n) : Γ ⊢[PRAAx] classOneMask one j ≐ one :=
  eqb_of_eq ((rem_one j).eqTrans (rem_one one).eqSymm)

private theorem zero_beyond (a : SmoothingData) (j y : PTm n)
    (hC : Γ ⊢[PRAAx] le one (scalarAt a.cutoff y))
    (outside : Γ ⊢[PRAAx] le (scalarAt a.cutoff y) j) :
    Γ ⊢[PRAAx] inst2 (smoothedBody a) j y ≐ zero := by
  rw [smoothed_body_formula]
  let X := scalarAt a.cutoff y
  have positive := Common.pos_of_one_le (le_trans hC outside)
  have cap := le_trans (mul_le_mul_right (quo (fact X) j) outside)
    (Division.mul_quo_le (x := fact X) positive)
  exact mul_eq_zero_of_right cap

/-- The omitted far tail is exactly zero, including an integer
at the smoothing endpoint. -/
theorem smoothed_prefix (a : SmoothingData) (N y : PTm n)
    (hC : Γ ⊢[PRAAx] le one (scalarAt a.cutoff y)) (hN : Γ ⊢[PRAAx] le (scalarAt a.cutoff y) N) :
    Γ ⊢[PRAAx] ap2 (sumF (smoothedBody a)) N y ≐ smoothedNumerator a y := by
  let C := scalarAt a.cutoff y
  unfold smoothedNumerator
  have truncate (J : PTm n) (hJ : Γ ⊢[PRAAx] le C J) :
      Γ ⊢[PRAAx] ap2 (sumF (smoothedBody a)) J y ≐ ap2 (sumF (smoothedBody a)) C y := by
    ipra_sum_cut from hJ [_inside] with [hC] using [C,subst_scalarAt]
    exact zero_beyond a (scalarAt a.cutoff (Syn.shift y)+var 0) (Syn.shift y) hC (le_add_right _ _)
  exact (truncate N hN).eqTrans (truncate (succ C) (le_succ_self C)).eqSymm

theorem far (restrict : Bool) (s : SourceData) (M L : PTm 1) (y : PTm n)
    (hQ : Γ ⊢[PRAAx] le one (scalarAt s.conductor y))
    (hx : Γ ⊢[PRAAx] le one (scalarAt s.near y))
    (hN : Γ ⊢[PRAAx] le (scalarAt s.near y) (scalarAt s.far y))
    (hb : Γ ⊢[PRAAx] le one (scalarAt s.base y))
    (div : Γ ⊢[PRAAx] dvd (scalarAt s.conductor y*scalarAt s.far y) (scalarAt s.base y)) :
    let N := scalarAt s.far y
    let z := pairT (scalarAt M y) (fact (scalarAt L y))
    let W := offWeight (scalarAt s.near y) N (scalarAt s.base y)
    Γ ⊢[PRAAx] ap2 (sumF (body restrict false s wt)) N (pairT y z) ≐
      W*smoothedNumerator (smoothing restrict false s M L) y := by
  intro N z W
  let a := smoothing restrict false s M L
  have endpoint : Γ ⊢[PRAAx] le one (scalarAt a.cutoff y) := le_trans hx hN
  refine Prf.eqTrans ?_ (congrMul (.eqRefl W) (smoothed_prefix a N y endpoint (le_refl N)))
  refine sum_scale_bounded _ _ _ _ _ _ ?_
  ipra_enter [_inside] with [hQ,hx,hN,hb,div] using [N,z,W,subst_scalarAt,subst_offWeight,fact,subst_ap2]
  let y' := Syn.shift y
  let j : PTm (n+1) := var 0
  let D := scalarAt s.twist y'
  let Q := scalarAt s.conductor y'
  let X := scalarAt s.near y'
  let N' := scalarAt s.far y'
  let B := scalarAt s.base y'
  let M' := scalarAt M y'
  let F := fact (scalarAt L y')
  let z' := pairT M' F
  refine (body_at restrict false s wt j y' z').eqTrans ?_
  rw [smoothed_body_formula]
  cases restrict
  · change _ ⊢[PRAAx] one*Lam wt j z'*TerminalGainPlaceCorrection.farValue D j X N' B ≐
      offWeight X N' B*(twistedResidue D (scalarAt a.modulus y') j*Lam wt j z'*
        monus (N'*quo (fact N') j) (fact N'))
    have qOne : scalarAt a.modulus y' = (one : PTm (n+1)) := by
      change scalarAt (one : PTm 1) y' = _
      simp only [scalarAt,one,PTm.subst_succ,PTm.subst_zero]
    rw [qOne]
    refine Prf.eqTrans ?_ ((TerminalGainClassKernel.far_weighted D one j Q X N' B M' F hQ hx hN hb div).eqTrans ?_)
    · exact congrMul (congrMul (class_at_one j).eqSymm (.eqRefl _)) (.eqRefl _)
    · exact congrMul (.eqRefl _) (congrMul (.eqRefl _) (congrMonus (.eqRefl _) (one_mul _)))
  · exact (TerminalGainClassKernel.far_weighted D (scalarAt s.modulus y') j Q X N' B M' F hQ hx hN hb div).eqTrans
      (congrMul (.eqRefl _) (congrMul (.eqRefl _) (congrMonus (.eqRefl _) (one_mul _))))

theorem near (s : SourceData) (M L : PTm 1) (y : PTm n)
    (hx : Γ ⊢[PRAAx] le one (scalarAt s.near y))
    (hN : Γ ⊢[PRAAx] le (scalarAt s.near y) (scalarAt s.far y)) :
    let N := scalarAt s.far y
    let X := scalarAt s.near y
    let b := scalarAt s.base y
    let z := pairT (scalarAt M y) (fact (scalarAt L y))
    Γ ⊢[PRAAx] fact X*ap2 (sumF (body true true s wt)) N (pairT y z) ≐
      (fact N*b)*smoothedNumerator (smoothing true true s M L) y := by
  intro N X b z
  let a := smoothing true true s M L
  refine Prf.eqTrans ?_ (congrMul (.eqRefl (fact N*b)) (smoothed_prefix a N y hx hN))
  have scaled (J : PTm n) :
      Γ ⊢[PRAAx] fact X*ap2 (sumF (body true true s wt)) J (pairT y z) ≐
        (fact N*b)*ap2 (sumF (smoothedBody a)) J y := by
    ipra_sum_lin on J [_inside] with [hN] using [N,X,b,z,subst_scalarAt,fact,subst_ap2]
    let y' := Syn.shift y
    let j : PTm (n+1) := var 0
    let M' := scalarAt M y'
    let F := fact (scalarAt L y')
    ipra_rw [body_at true true s wt j y' (pairT M' F)]
    rw [smoothed_body_formula]
    exact (TerminalGainClassKernel.near_weighted (scalarAt s.twist y') (scalarAt s.modulus y') j
      (scalarAt s.near y') (scalarAt s.far y') (scalarAt s.base y') M' F hN).eqTrans
      (congrMul (.eqRefl _) (congrMul (.eqRefl _) (congrMonus (.eqRefl _) (one_mul _))))
  exact scaled N

#print axioms smoothed_prefix
#print axioms far
#print axioms near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainClassSmooth
