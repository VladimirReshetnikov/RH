import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarPrecision
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearLabel
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSylvesterDistribution

/-! # A disjoint family of equally large fibers of the Sylvester map

Index the right-hand sides by residue matrices R at the lower
precision q, placing the lifted W R in the upper right block.
A polynomial killing W whose value on T has a left multiple hI
gives a common positive count. A left inverse at precision q separates the fibers at h q. -/

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {P q h m t W T D L R S y k : PTm n} {F : PTm 2}

def shearTarget (q P m t W h R : PTm n) :=
  mul P m t t (shearLabel q P m t W R) (scalarMatrix P t h)

def shearCount (q P m t W T h R : PTm n) :=
  affineHomCount P m t W T (shearTarget q P m t W h R)

ipra_subst shearTarget [subst_mul,subst_shearLabel,subst_scalarMatrix]
ipra_subst shearCount [subst_affineHomCount,subst_shearTarget]

theorem shearCount_eq (q R : PTm n) (hp : Γ ⊢[PRAAx] le two P)
    (ht : Γ ⊢[PRAAx] lt T (size P t t)) (hw : Γ ⊢[PRAAx] horner F P m W y k ≐ zero)
    (hs : Γ ⊢[PRAAx] mul P t t t D (horner F P t T y k) ≐ scalarMatrix P t h) :
    Γ ⊢[PRAAx] shearCount q P m t W T h R ≐ homCount P m t W T :=
  multiple_affine_count (shearLabel q P m t W R) hp ht hw hs

theorem shearCount_positive (q R : PTm n) (hp : Γ ⊢[PRAAx] le two P)
    (ht : Γ ⊢[PRAAx] lt T (size P t t)) (hw : Γ ⊢[PRAAx] horner F P m W y k ≐ zero)
    (hs : Γ ⊢[PRAAx] mul P t t t D (horner F P t T y k) ≐ scalarMatrix P t h) :
    Γ ⊢[PRAAx] le one (shearCount q P m t W T h R) :=
  le_congr (.eqRefl _) (shearCount_eq q R hp ht hw hs).eqSymm
    (homCount_positive _ _ _ _ (le_trans Common.one_le_two hp))

theorem shearTarget_injective (hp : Γ ⊢[PRAAx] le two P) (hq : Γ ⊢[PRAAx] le two q)
    (hh : Γ ⊢[PRAAx] le one h) (e : Γ ⊢[PRAAx] P ≐ h*q)
    (hl : Γ ⊢[PRAAx] mul q m m m L (changeBase P q m m W) ≐ unit q m)
    (hr : Γ ⊢[PRAAx] lt R (size q m t)) (hs : Γ ⊢[PRAAx] lt S (size q m t))
    (a : Γ ⊢[PRAAx] shearTarget q P m t W h R ≐ shearTarget q P m t W h S) :
    Γ ⊢[PRAAx] R ≐ S := by
  have l := le_trans Common.one_le_two hp
  exact shearLabel_injective hq l (dvd_of_multiple (e.eqTrans (IPRA.mul_comm _ _))) hl hr hs
    (reduce_of_scalar_eq hp (le_trans Common.one_le_two hq) hh e
      (shearLabel_lt q m t W R l) (shearLabel_lt q m t W S l) a)

#print axioms shearCount_eq
#print axioms shearCount_positive
#print axioms shearTarget_injective

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
