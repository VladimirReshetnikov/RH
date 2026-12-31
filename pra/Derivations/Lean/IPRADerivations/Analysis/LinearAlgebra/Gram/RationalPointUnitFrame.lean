import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFillUnitFrames
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameError
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointCovering

/-! # A regular frame approximating a scalar multiple of the identity

Round only the U columns containing algebra units in the patched lattice.
Extending by regular multiplication preserves local integrality and puts
the squared Hilbert–Schmidt error below U times the one-column cost. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 43000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBorderScale (border subst_border)
open RationalCovering (cost subst_cost)
open RationalDeterminantOrder (dualWitness subst_dualWitness)
open RationalDivision (rationalEq_symm rationalEq_trans)
open RationalGrid (fillUnits subst_fillUnits fillUnits_regular fillUnits_column)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_left matSub_congr_matEq
  matSub_anti)
open RationalOrderLaws (rationalLE_of_rationalEq_left)
open RationalPositiveDefiniteEquivalence (quadForm_neg)
open RationalPositiveDefiniteInverse (quadForm_congr_vec subst_ratInv)
open RationalProjectedEnergy (unitEnergy subst_unitEnergy unitEnergyBound blockNorm)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol basisTraceGram subst_basisTraceGram
  blockMetric isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L : PTm 2}
variable {E a C U h D t p X r K j : PTm n}

def unitTarget (q U h j : PTm n) :=
  matMul (border q (U*h)) (stdCol (U*h) (j*h)) (U*h) (U*h) one

private def frameArgs (H U h D t q : PTm n) :=
  pairT (pairT H (pairT U h)) (pairT D (pairT t q))

private def frameBody (L : PTm 2) : PTm 2 :=
  let z := fstT (var 1)
  let w := sndT (var 1)
  let U := fstT (sndT z)
  let h := sndT (sndT z)
  pointColumn L (fstT z) U h (fstT w) (fstT (sndT w)) (unitTarget (sndT (sndT w)) U h (var 0))

def pointFrame (L : PTm 2) (E H U h D t q : PTm n) :=
  fillUnits (frameBody L) E U h (frameArgs H U h D t q)

ipra_subst unitTarget [subst_matMul,subst_border,subst_stdCol]
ipra_subst frameArgs [subst_pairT]
ipra_subst pointFrame [subst_fillUnits,subst_frameArgs]

private theorem frameBody_at (L : PTm 2) (H U h D t q j : PTm n) :
    Γ ⊢[PRAAx] inst2 (frameBody L) j (frameArgs H U h D t q) ≐
      pointColumn L H U h D t (unitTarget q U h j) := by
  ipra_eval! [frameBody,frameArgs,subst_pointColumn,subst_unitTarget]

theorem pointFrame_regular (L : PTm 2) (H U D t q : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h) :
    Γ ⊢[PRAAx] isBlockAlgMat E a U U h (pointFrame L E H U h D t q) :=
  fillUnits_regular (frameBody L) U (frameArgs H U h D t q) alg

theorem pointFrame_column (L : PTm 2) (H D t q : PTm n) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] matEq (matMul (pointFrame L E H U h D t q) (stdCol (U*h) (j*h)) (U*h) (U*h) one)
      (pointColumn L H U h D t (unitTarget q U h j)) (U*h) one := by
  unfold traceBasis at b
  ipra_rcases b as ⟨hh,star,_,_,unit,_⟩
  exact matEq_trans (fillUnits_column (frameBody L) (frameArgs H U h D t q)
    star.andE₁.andE₁ hh unit hj) (matEq_of_eq (frameBody_at L H U h D t q j))

theorem pointFrame_local (q : PTm n) (hp : Γ ⊢[PRAAx] prime p) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (f : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D t)
    (w : Γ ⊢[PRAAx] dualWitness (basisTraceGram E C h) X h r K)
    (ix : Γ ⊢[PRAAx] integerRect X r h) :
    let H := basisTraceGram E C h
    Γ ⊢[PRAAx] localFrame E a H p (point L p D (U*h) t) (pointFrame L E H U h D t q) U h := by
  dsimp only
  unfold pointFrame
  refine localFrame_of_fillUnits hp b (isometric_at hp b.andE₂.andE₁.andE₁ f) ?_
  unfold integralFillImages
  ipra_enter [_hj] with [hp,b,f,w,ix] using [subst_prime,subst_traceBasis,subst_isometricPoint,
    subst_basisTraceGram,subst_dualWitness,subst_integerRect,subst_integralRect,subst_matMul,
    subst_ratInv,subst_point,subst_inst2,subst_frameArgs]
  ipra_scope j _ _ shifting [E,C,U,h,D,t,q]
  ipra_rw [frameBody_at L (basisTraceGram E' C' h') U' h' D' t' q' j]
    using [subst_integralRect,subst_matMul]
  unfold traceBasis at b
  ipra_rcases b as ⟨_,star,_,_,_,dual⟩
  exact point_integral _ hp star.andE₁ f dual.andE₁ w ix

theorem pointFrame_unit_error (q : PTm n) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (f : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D t)
    (w : Γ ⊢[PRAAx] dualWitness (basisTraceGram E C h) X h r K)
    (ix : Γ ⊢[PRAAx] integerRect X r h) (hj : Γ ⊢[PRAAx] lt j U) :
    let H := basisTraceGram E C h
    let m := U*h
    let Y := pointFrame L E H U h D t q
    Γ ⊢[PRAAx] rationalLE (unitEnergy H (matSub Y (border q m) m m) U U h j)
      (natCode (cost m K)) := by
  intro H m Y
  let x := unitTarget q U h j
  let y := pointColumn L H U h D t x
  have e := matEq_trans (matMul_sub_left Y (border q m) (stdCol m (j*h)) m m one)
    (matSub_congr_matEq (pointFrame_column L H D t q b hj) (matEq_refl x m one))
  have neg := matEq_trans e (matSub_anti x y m one)
  unfold traceBasis at b
  ipra_rcases b as ⟨_,star,_,_,_,dual⟩
  exact rationalLE_of_rationalEq_left (rationalEq_symm (rationalEq_trans
    (quadForm_congr_vec neg) (quadForm_neg (blockMetric H U h) (matSub x y m one) m)))
    (point_error x star.andE₁ f dual.andE₁ w ix)

theorem pointFrame_error (q : PTm n) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (f : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D t)
    (w : Γ ⊢[PRAAx] dualWitness (basisTraceGram E C h) X h r K)
    (ix : Γ ⊢[PRAAx] integerRect X r h) :
    let H := basisTraceGram E C h
    let m := U*h
    let Y := pointFrame L E H U h D t q
    Γ ⊢[PRAAx] rationalLE (blockNorm H (matSub Y (border q m) m m) U h)
      (natCode (U*cost m K)) := by
  dsimp only
  refine frame_error q b (pointFrame_regular L _ U D t q b.andE₂.andE₁.andE₁.andE₁) ?_
  unfold unitEnergyBound
  ipra_enter [hj] with [b,f,w,ix] using [subst_traceBasis,subst_isometricPoint,subst_dualWitness,
    subst_integerRect,subst_basisTraceGram,subst_rationalLE,subst_unitEnergy,subst_matSub,
    subst_pointFrame,subst_border,subst_natCode,subst_cost]
  exact pointFrame_unit_error (Syn.shift q) b f w ix hj

#print axioms subst_pointFrame
#print axioms pointFrame_regular
#print axioms pointFrame_column
#print axioms pointFrame_local
#print axioms pointFrame_unit_error
#print axioms pointFrame_error

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
