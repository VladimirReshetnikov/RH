import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointShortFrame
import IPRADerivations.Core.BoundedSums

/-! # Padding finitely supported isometries for the frame table

The decoder V reads a pair (d,t) at row i of a family with parameter z.
Use the original point through d and the identity thereafter. The larger
cutoff D belongs to the table, so changing it leaves the frame computed
at d unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.RangeMaximum (maxT subst_maxT le_maxT_l le_maxT_r)
open RationalCovering (frameScale)
open RationalDeterminantOrder (dualWitness subst_dualWitness)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a H C U h K X r : PTm n}

def familyArgs (E C U h K z : PTm n) :=
  pairT z (pairT (pairT U h) (pairT K (pairT E C)))

ipra_subst familyArgs [subst_pairT]

/-- The local program receives the row index paired with the class payload. -/
def paddedRows (L V : PTm 2) : PTm 2 :=
  let w := sndT (var 1)
  let x := sndT (sndT (sndT w))
  let row := inst2 V (fstT (var 1)) (fstT x)
  point L (var 0) (fstT row) (fstT w * fstT (sndT w)) (sndT row)

theorem padded_at (L V : PTm 2) (p E C U h K z D i : PTm n) :
    Γ ⊢[PRAAx] inst2 (paddedRows L V) p (pairT i (payload U h D (familyArgs E C U h K z))) ≐
      point L p (fstT (inst2 V i z)) (U*h) (sndT (inst2 V i z)) := by
  ipra_eval! [paddedRows,payload,familyArgs,subst_point,subst_inst2]

theorem padded_point (L V : PTm 2) (p E C U h K z D i : PTm n)
    (hd : Γ ⊢[PRAAx] le (fstT (inst2 V i z)) D) :
    Γ ⊢[PRAAx] point (paddedRows L V) p D (U*h) (pairT i (payload U h D (familyArgs E C U h K z))) ≐
      point L p (fstT (inst2 V i z)) (U*h) (sndT (inst2 V i z)) := by
  let u := pairT i (payload U h D (familyArgs E C U h K z))
  ipra_rcases lt_or_le D p as above | below with [hd]
  · exact (point_gt (paddedRows L V) p D (U*h) u above).eqTrans
      (point_gt L p _ _ _ (lt_of_le_of_lt hd above)).eqSymm
  exact (point_le (paddedRows L V) p D (U*h) u below).eqTrans (padded_at L V p E C U h K z D i)

theorem padded_isometric (L V : PTm 2) (C K z D i : PTm n)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (f : Γ ⊢[PRAAx] isometricPoint L E a H U h (fstT (inst2 V i z)) (sndT (inst2 V i z))) :
    Γ ⊢[PRAAx] isometricPoint (paddedRows L V) E a H U h D
      (pairT i (payload U h D (familyArgs E C U h K z))) := by
  unfold isometricPoint
  ipra_enter [_le,hp] with [alg,f] using [subst_prime,subst_isCommRatAlg,subst_isometricPoint,
    subst_inst2,subst_payload,subst_familyArgs,subst_pairT]
  ipra_scope p _ _ shifting [E,C,U,h,K,z,D,i]
  ipra_rw [padded_at L V p E' C' U' h' K' z' D' i'] using [subst_isometry]
  exact isometric_at hp alg f

def frameCutoff (d Y m : PTm n) :=
  let A := frame (identityMat m) Y m
  maxT d (maxT (succ A) (succ (ratInv A m)))

ipra_subst frameCutoff [subst_maxT,subst_frame,subst_identityMat,subst_ratInv]

/-- It suffices to cover the original support and the two code successors
for the same frame, even though the local test runs through D. -/
theorem padded_tests (L V : PTm 2) (z D i : PTm n)
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (f : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h
      (fstT (inst2 V i z)) (sndT (inst2 V i z)))
    (w : Γ ⊢[PRAAx] dualWitness (basisTraceGram E C h) X h r K)
    (ix : Γ ⊢[PRAAx] integerRect X r h)
    (size : let d := fstT (inst2 V i z)
      let Y := shortPointFrame L E C U h d (sndT (inst2 V i z)) K
      Γ ⊢[PRAAx] le (frameCutoff d Y (U*h)) D) :
    let Y := shortPointFrame L E C U h (fstT (inst2 V i z)) (sndT (inst2 V i z)) K
    Γ ⊢[PRAAx] frameTests (paddedRows L V) E a (basisTraceGram E C h) Y U h D
      (pairT i (payload U h D (familyArgs E C U h K z))) := by
  dsimp only at size ⊢
  unfold frameCutoff at size
  have codes := le_trans (le_maxT_r _ _) size
  refine .andI (le_trans (le_maxT_l _ _) codes) (.andI (le_trans (le_maxT_r _ _) codes) ?_)
  ipra_enter [_le,hp] with [b,f,w,ix] using [subst_traceBasis,subst_isometricPoint,subst_basisTraceGram,
    subst_dualWitness,subst_integerRect,subst_prime,subst_inst2,subst_payload,subst_familyArgs,
    subst_shortPointFrame,subst_pairT]
  ipra_scope p _ _ shifting [E,C,U,h,K,z,D,i]
  ipra_rw [padded_at L V p E' C' U' h' K' z' D' i'] using [subst_localFrame]
  exact pointFrame_local (frameScale (U'*h') U' K') hp b f w ix

#print axioms padded_at
#print axioms padded_point
#print axioms padded_isometric
#print axioms subst_frameCutoff
#print axioms padded_tests

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
