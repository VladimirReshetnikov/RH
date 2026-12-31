import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransitionWord
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicMaximalReference

/-! # Principal level words for the selected maximal representatives -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 56000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
open RationalDoubleCoset
open RationalProjectedEnergy (gramArray translatedArray)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def refWord (Y L mask : PTm 2) (N E C P U D b K x i : PTm n) :=
  levelWord Y L U (two*phi P) D K x i (reference Y L mask N E C P U D b x i)

ipra_subst refWord [subst_levelWord,subst_reference,phi]

def levelArgs (N E C P U D b K x : PTm n) :=
  pairT N (pairT E (pairT C (pairT P (pairT U (pairT D (pairT b (pairT K x)))))))

ipra_subst levelArgs [subst_pairT]

def levelTag (Y L mask : PTm 2) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 8 (var 1)))
    (refWord Y L mask (var 1) (var 2) (var 3) (var 4) (var 5)
      (var 6) (var 7) (var 8) (var 9) (var 0) : PTm 10)

theorem level_tag_at (Y L mask : PTm 2) (N E C P U D b K x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (levelTag Y L mask) i (levelArgs N E C P U D b K x) ≐
      refWord Y L mask N E C P U D b K x i := by
  refine (subst_pairVector_eq (k := 8)
    (refWord Y L mask (var 1) (var 2) (var 3) (var 4) (var 5)
      (var 6) (var 7) (var 8) (var 9) (var 0)) i ![N,E,C,P,U,D,b,K,x]).eqTrans ?_
  rw [subst_refWord]
  exact .eqRefl _

theorem level_tag_bound (Y L mask : PTm 2) (N E C P U D b K x : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] boundedVia mask (levelTag Y L mask) N (pw K (two*phi P*(U*U)))
      (classArgs E C P U D x) (levelArgs N E C P U D b K x) := by
  unfold boundedVia
  ipra_enter [_hi,_ai] with [hk] using [subst_inst2,subst_classArgs,subst_levelArgs,pw,phi]
  exact lt_congr (level_tag_at Y L mask _ _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _)
    (level_word_bound _ _ _ _ _ _ _ _ _ hk)

variable {Y L mask : PTm 2} {N E a C P U D R b K x i j : PTm n}

theorem level_tag_iff (hk : Γ ⊢[PRAAx] le one K)
    (o : Γ ⊢[PRAAx] traceBasis E a C (two*phi P))
    (t : Γ ⊢[PRAAx] frameTable Y L mask N E a C P U D R x)
    (hf : Γ ⊢[PRAAx] le one (phi P))
    (s : Γ ⊢[PRAAx] shortPairs (gramArray (readRow Y)) (translatedArray (readRow Y) (patchProgram Y L))
      mask N P U b (classArgs E C P U D x))
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 mask i (classArgs E C P U D x) ≐ zero))
    (hj : Γ ⊢[PRAAx] lt j N) (aj : Γ ⊢[PRAAx] neg (inst2 mask j (classArgs E C P U D x) ≐ zero))
    (e : Γ ⊢[PRAAx] frameIndex Y L mask N E C P U D b x i ≐ frameIndex Y L mask N E C P U D b x j) :
    let tag := fun z => inst2 (levelTag Y L mask) z (levelArgs N E C P U D b K x)
    Γ ⊢[PRAAx] Fm.iff (tag i ≐ tag j) (principalLevel Y L U (two*phi P) D K x i j) := by
  have ir := (reference_factor o t hf s hi ai).andE₂.andE₁
  have jr := reference_factor o t hf s hj aj
  have eq := reference_eq e
  ipra_rw [eq] at ir using [subst_reference,subst_classFactor]
  ipra_rw [level_tag_at Y L mask N E C P U D b K x i,level_tag_at Y L mask N E C P U D b K x j]
    using [subst_inst2,subst_levelArgs]
  unfold refWord
  ipra_rw [eq] using [subst_reference,subst_levelWord]
  exact level_word_iff hk o (frame_table_at t hj aj) jr.andE₁ ir jr.andE₂.andE₁ jr.andE₂.andE₂

#print axioms level_tag_at
#print axioms level_tag_bound
#print axioms level_tag_iff

end LeanProofs.IPRA.Analysis.CyclotomicFrame
