import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.CyclicProjector
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ShiftedResidue
import IPRADerivations.Foundations.SignedReindex

/-! # The Ramanujan sum over each residue class of a proper divisor vanishes -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra exports
open ShiftedDivisors (modSub subst_modSub modSub_lt modSub_twice modSub_residue)
open GRH.HeckeColengthFiniteInvolution (boundedLeftInverse)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P d F u : PTm n}

private def reflectBody : PTm 2 :=
  modSub (fstT (fstT (sndT (var 1)))) (sndT (fstT (sndT (var 1)))) (var 0)

private theorem reflect_at (P c F u : PTm n) :
    Γ ⊢[PRAAx] inst2 reflectBody u (pairT F (pairT (pairT P c) P)) ≐ modSub P c u := by
  ipra_eval [reflectBody,subst_modSub]

private theorem reflected (hp : Γ ⊢[PRAAx] P ≐ succ (pred P)) (c F : PTm n) :
    Γ ⊢[PRAAx] boundedLeftInverse reflectBody reflectBody P (pairT F (pairT (pairT P c) P)) := by
  unfold boundedLeftInverse
  ipra_enter [hu] with [hp] using [subst_inst2]
  ipra_rw* [reflect_at] using [subst_modSub,subst_inst2]
  exact .andI (modSub_lt hp _ _) (modSub_twice _ hp hu)

def residueMask : PTm 2 :=
  eqb (rem (var 0) (fstT (var 1))) (rem (sndT (var 1)) (fstT (var 1)))

theorem residue_at (u F c : PTm n) :
    Γ ⊢[PRAAx] inst2 residueMask u (pairT F c) ≐ eqb (rem u F) (rem c F) := by
  ipra_eval [residueMask]

private theorem reflected_term (hp : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (e : Γ ⊢[PRAAx] P ≐ d*F) (hu : Γ ⊢[PRAAx] lt u P) (c : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((signedDot (ZB.ofNat mulMask) (shiftRevZB samples)).val (modSub P c u)
      (pairT F (pairT (pairT P c) P))) ((signedDot (ZB.ofNat residueMask) samples).val u
      (pairT (pairT F c) P)) := by
  have a : Γ ⊢[PRAAx] ZT.eq ((ZB.ofNat mulMask).val (modSub P c u) F)
      ((ZB.ofNat residueMask).val u (pairT F c)) := by
    refine ZT.eq_of_parts ?_ (by simp [ZB.ofNat,ZB.val,inst2]; exact .eqRefl _)
    change Γ ⊢[PRAAx] inst2 mulMask (modSub P c u) F ≐ inst2 residueMask u (pairT F c)
    rw [mulMask_at]
    exact (modSub_residue c u hp e).eqTrans (residue_at _ _ _).eqSymm
  have b : Γ ⊢[PRAAx] ZT.eq (samples.val (modSub P c (modSub P c u)) P) (samples.val u P) := by
    exact ZT.eq_of_parts (congrInst2 _ (modSub_twice c hp hu) (.eqRefl _))
      (congrInst2 _ (modSub_twice c hp hu) (.eqRefl _))
  apply ZT.derive
  rw [ZT.toZ_eq (cyclicConv_term _ _ _ _ _ _ _), ZT.toZ_eq (signedDot_val _ _ _ _ _),
    ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq a, ZT.toZ_eq b]

theorem residue_sum (hp : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (e : Γ ⊢[PRAAx] P ≐ d*F) (hd : Γ ⊢[PRAAx] le two d) (c : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((signedDot (ZB.ofNat residueMask) samples).sum P (pairT (pairT F c) P))
      (ZT.ofNat zero) := by
  apply ZT.derive
  rw [← ZT.toZ_eq (subgroup_annihilate hp e hd c)]
  symm
  apply ZT.toZ_eq
  unfold cyclicConv
  refine Foundations.SignedReindex.sum_eq (reflected hp c F) ?_
  ipra_enter [hu] with [hp,e] using [subst_inst2,ZB.subst_val]
  ipra_rw [reflect_at] using [ZB.subst_val]
  exact reflected_term hp e hu _

#print axioms residue_sum

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
