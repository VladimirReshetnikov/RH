import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointExtensionality
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointFamily

/-! # Comparing two rational points independently of the family size

The sum of the two original support bounds suffices to compare a pair.
The resulting relation agrees with the comparison at every family cutoff
containing the two rows, even if some other rows are invalid. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.RangeMaximum (le_maxT_l)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem same_point_trans {L M R : PTm 2} {m A B D t u v : PTm n}
    (x : Γ ⊢[PRAAx] samePoint L M m A B t u) (y : Γ ⊢[PRAAx] samePoint M R m B D u v) :
    Γ ⊢[PRAAx] samePoint L R m A D t v := by
  unfold samePoint
  ipra_enter [hp] with [x,y] using [subst_samePoint,subst_prime,subst_point]
  exact (same_point_at x hp).eqTrans (same_point_at y hp)

def paddedArg (E C U h K z D i : PTm n) :=
  pairT i (payload U h D (familyArgs E C U h K z))

ipra_subst paddedArg [subst_pairT,subst_payload,subst_familyArgs]

theorem padded_same (L V : PTm 2) (E C U h K z D i : PTm n)
    (hd : Γ ⊢[PRAAx] le (fstT (inst2 V i z)) D) :
    Γ ⊢[PRAAx] samePoint (paddedRows L V) L (U*h) D (fstT (inst2 V i z))
      (paddedArg E C U h K z D i) (sndT (inst2 V i z)) := by
  unfold samePoint
  ipra_enter [_hp] with [hd] using [subst_prime,subst_point,subst_paddedArg,subst_inst2,subst_fstT,subst_sndT]
  ipra_scope p _ _ shifting [E,C,U,h,K,z,D,i]
  exact padded_point L V p E' C' U' h' K' z' D' i' hd

theorem family_same (L V : PTm 2) (E C U h K z : PTm n) {N i : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) :
    let D := familyCutoff L V N E C U h K z
    Γ ⊢[PRAAx] samePoint (paddedRows L V) L (U*h) D (fstT (inst2 V i z))
      (paddedArg E C U h K z D i) (sndT (inst2 V i z)) := by
  have size := family_bound L V E C U h K z hi
  dsimp only [frameCutoff] at size
  exact padded_same L V E C U h K z _ i (le_trans (le_maxT_l _ _) size)

def pairCutoff (V : PTm 2) (i j z : PTm n) :=
  fstT (inst2 V i z) + fstT (inst2 V j z)

ipra_subst pairCutoff [subst_inst2,subst_fstT]

def pairEquivalent (F : TransportLevel) (L V : PTm 2) (E a H C U h K c i j z : PTm n) :=
  let D := pairCutoff V i j z
  equivalentAt F (paddedRows L V) E a H U h D c
    (paddedArg E C U h K z D i) (paddedArg E C U h K z D j)

ipra_subst pairEquivalent [subst_equivalentAt,subst_pairCutoff,subst_paddedArg]

theorem pair_same (L V : PTm 2) (E C U h K i j z : PTm n) :
    let D := pairCutoff V i j z
    Γ ⊢[PRAAx] samePoint (paddedRows L V) L (U*h) D (fstT (inst2 V i z))
      (paddedArg E C U h K z D i) (sndT (inst2 V i z)) ⋏
      samePoint (paddedRows L V) L (U*h) D (fstT (inst2 V j z))
        (paddedArg E C U h K z D j) (sndT (inst2 V j z)) :=
  .andI (padded_same L V E C U h K z (pairCutoff V i j z) i (le_add_right _ _))
    (padded_same L V E C U h K z (pairCutoff V i j z) j (le_add_left _ _))

theorem pair_isometric (L V : PTm 2) (C K i j z : PTm n) {E a H U h : PTm n}
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (fi : Γ ⊢[PRAAx] isometricPoint L E a H U h (fstT (inst2 V i z)) (sndT (inst2 V i z)))
    (fj : Γ ⊢[PRAAx] isometricPoint L E a H U h (fstT (inst2 V j z)) (sndT (inst2 V j z))) :
    let D := pairCutoff V i j z
    Γ ⊢[PRAAx] isometricPoint (paddedRows L V) E a H U h D (paddedArg E C U h K z D i) ⋏
      isometricPoint (paddedRows L V) E a H U h D (paddedArg E C U h K z D j) :=
  .andI (padded_isometric L V C K z (pairCutoff V i j z) i alg fi)
    (padded_isometric L V C K z (pairCutoff V i j z) j alg fj)

theorem pair_family_iff (F : TransportLevel) (L V : PTm 2) (E a H C U h K c z : PTm n)
    {N i j : PTm n} (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    let D := familyCutoff L V N E C U h K z
    Γ ⊢[PRAAx] Fm.iff (pairEquivalent F L V E a H C U h K c i j z)
      (equivalentAt F (paddedRows L V) E a H U h D c
        (paddedArg E C U h K z D i) (paddedArg E C U h K z D j)) := by
  have x := pair_same (Γ := Γ) L V E C U h K i j z
  exact same_point_equivalent F E a H c
    (same_point_trans x.andE₁ (same_point_symm (family_same L V E C U h K z hi)))
    (same_point_trans x.andE₂ (same_point_symm (family_same L V E C U h K z hj)))

#print axioms same_point_trans
#print axioms subst_paddedArg
#print axioms padded_same
#print axioms family_same
#print axioms subst_pairCutoff
#print axioms subst_pairEquivalent
#print axioms pair_same
#print axioms pair_isometric
#print axioms pair_family_iff

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
