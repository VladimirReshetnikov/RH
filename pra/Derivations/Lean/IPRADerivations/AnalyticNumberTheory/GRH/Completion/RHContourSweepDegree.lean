import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourSweepExit

/-! A single degree payment suffices for the three segments and the
exit. The largest precision occurs at the start. No enumeration of
the intermediate clock constraints is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourSweepDegree

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (backward backward_succ backward_zero
  backward_index_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open AgreementChainModel (modelRadius modelCap)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderTwoRadiusChain (clock clock_zero clock_succ)
open PrimeRemainderTwoRadiusOverlap (stepPrecision)
open PrimeRemainderTwoRadiusPropagation (inputPrecision)
open RHContourRowCode (demand demand_at)
open RHContourRowPath (precision)
open RHContourSegmentPath (funded)
open RHContourSweep (before costs startBits)
open WideTransformPair (stepDemand)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem grow (M k i : PTm n) : Γ ⊢[PRAAx] le k (clock M k i) := by
  ipra_induct_upto i
  · exact le_congr (.eqRefl _) (clock_zero M k).eqSymm (le_refl _)
  · ipra_step [ih,_hlt]
    exact le_trans ih (le_congr (.eqRefl _) (clock_succ _ _ _).eqSymm
      (by ipra_le! using [stepPrecision,inputPrecision]))

theorem demand_grows (B N k : PTm n) : Γ ⊢[PRAAx] le k (stepDemand B N k) :=
  le_trans (le_add_right _ _) (le_trans (grow B (k+two) (num 8))
    (by ipra_le! using [stepDemand,inputPrecision]))

private theorem mono_step (T p B N j : PTm n) :
    Γ ⊢[PRAAx] le (backward demand T p j (pairT B N)) (backward demand T p (succ j) (pairT B N)) :=
  le_congr (.eqRefl _) ((backward_succ _ _ _ _ _).eqTrans (demand_at _ _ _ _)).eqSymm
    (demand_grows _ _ _)

private theorem mono_add (T p B N j i : PTm n) :
    Γ ⊢[PRAAx] le (backward demand T p j (pairT B N)) (backward demand T p (j+i) (pairT B N)) := by
  ipra_induct_upto i
  · exact le_congr (.eqRefl _) (backward_index_congr _ _ _ _ (add_zero _).eqSymm) (le_refl _)
  · ipra_step [ih,_hlt]
    exact le_trans ih (le_congr (.eqRefl _) (backward_index_congr _ _ _ _ (add_succ _ _).eqSymm)
      (mono_step _ _ _ _ _))

private theorem mono (T p B N j i : PTm n) (h : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] le (backward demand T p j (pairT B N)) (backward demand T p i (pairT B N)) :=
  le_congr (.eqRefl _) (backward_index_congr _ _ _ _ (eq_add_of_le h).eqSymm)
    (mono_add _ _ _ _ _ _)

theorem before_ge (Ru Rt F M L B N T p : PTm n) :
    Γ ⊢[PRAAx] le p (before Ru Rt F M L B N T p) :=
  le_congr (backward_zero _ _ _ _) (.eqRefl _)
    (mono T p (B+modelCap Ru Rt one F M L) N zero (monus T zero) (zero_le _))

theorem before_top (Ru Rt F M L B N T p i : PTm n) :
    Γ ⊢[PRAAx] le (precision Ru Rt F M L B N T p i) (before Ru Rt F M L B N T p) :=
  mono T p (B+modelCap Ru Rt one F M L) N (monus T i) (monus T zero)
    (le_congr (.eqRefl _) (monus_zero T).eqSymm (Common.monus_le_self _ _))

def enough (Ru Rt F M N top : PTm n) : Fm PTm n :=
  le (binaryLength (modelRadius Ru Rt F M)+(top+two)) (succ N)

ipra_subst enough [modelRadius]

theorem pay (Ru Rt F M N top k : PTm n)
    (h : Γ ⊢[PRAAx] enough Ru Rt F M N top) (hk : Γ ⊢[PRAAx] le k top) :
    Γ ⊢[PRAAx] le (modelRadius Ru Rt F M*unit (k+two)) (one*unit (succ N)) := by
  let r := modelRadius Ru Rt F M
  have hr : Γ ⊢[PRAAx] le r (unit (binaryLength r)) := (binary_length_correct _).andE₁
  have bound := le_trans (add_le_add_left (binaryLength r) (add_le_add_right two hk)) h
  exact le_trans (mul_le_mul_right _ hr)
    (le_congr (pw_add two (binaryLength r) (k+two)) (one_mul _).eqSymm
      (pw_le_pw_exp Common.one_le_two bound))

theorem segment (Ru Rt F M L B N T p top : PTm n)
    (h : Γ ⊢[PRAAx] enough Ru Rt F M N top)
    (hs : Γ ⊢[PRAAx] le (before Ru Rt F M L B N T p) top) :
    Γ ⊢[PRAAx] funded Ru Rt F M L B N T p := by
  unfold funded
  ipra_enter [_hi] with [h,hs] using [modelRadius]
  exact pay _ _ _ _ _ _ _ h (le_trans (before_top _ _ _ _ _ _ _ _ _ _) hs)

theorem all_costs (Ru Rt F M L B N T p : PTm n)
    (h : Γ ⊢[PRAAx] enough Ru Rt F M N (startBits Ru Rt F M L B N T p)) :
    Γ ⊢[PRAAx] costs Ru Rt F M L B N T p ⋏ le p (startBits Ru Rt F M L B N T p) := by
  let c := before Ru Rt F M L B N T
  have h1 := before_ge (Γ := Γ) Ru Rt F M L B N T p
  have h2 := before_ge (Γ := Γ) Ru Rt F M L B N T (c p)
  have h3 := before_ge (Γ := Γ) Ru Rt F M L B N T (c (c p))
  have both := le_trans h2 h3
  exact .andI (.andI (segment _ _ _ _ _ _ _ _ _ _ h (le_refl _))
    (.andI (segment _ _ _ _ _ _ _ _ _ _ h h3) (segment _ _ _ _ _ _ _ _ _ _ h both)))
    (le_trans h1 both)

#print axioms demand_grows
#print axioms pay
#print axioms all_costs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourSweepDegree
