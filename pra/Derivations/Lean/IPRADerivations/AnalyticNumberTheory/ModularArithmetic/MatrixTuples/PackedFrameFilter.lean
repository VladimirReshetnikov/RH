import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTrialHom
import IPRADerivations.Foundations.FilteredPartition

/-! # Partitioning intertwiners by the residual of a frame -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (keepZero keepNonzero keepZero_of keepNonzero_of of_keepZero of_keepNonzero rank rank_partition)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t l d T B V D : PTm n}

def leftProduct : PTm 2 :=
  let a := fstT (var 1)
  mul (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a)) (sndT (var 1)) (var 0)

def insideTest := keepZero homTest leftProduct
def outsideTest := keepNonzero homTest leftProduct

def filterData (p t d T B D : PTm n) :=
  pairT (homData p t d T B) (dims p t t d D)

def insideCount (p t d T B D : PTm n) := rank insideTest (size p t d) (filterData p t d T B D)

def outsideCount (p t d T B D : PTm n) := rank outsideTest (size p t d) (filterData p t d T B D)

ipra_subst filterData [subst_homData,subst_dims]
ipra_subst insideCount [rank,subst_size,subst_filterData]
ipra_subst outsideCount [rank,subst_size,subst_filterData]

theorem leftProduct_at (p t l d M A : PTm n) :
    Γ ⊢[PRAAx] inst2 leftProduct A (dims p t l d M) ≐ mul p t l d M A := by
  unfold dims
  ipra_eval [leftProduct,subst_mul]

theorem inside_of (e : Γ ⊢[PRAAx] mul p t t d T V ≐ mul p t d d V B)
    (a : Γ ⊢[PRAAx] mul p t t d D V ≐ zero) :
    Γ ⊢[PRAAx] neg (inst2 insideTest V (filterData p t d T B D) ≐ zero) :=
  keepZero_of (homTest_of_mul e) ((leftProduct_at _ _ _ _ _ _).eqTrans a)

theorem of_inside (h : Γ ⊢[PRAAx] neg (inst2 insideTest V (filterData p t d T B D) ≐ zero)) :
    Γ ⊢[PRAAx] (mul p t t d T V ≐ mul p t d d V B) ⋏ mul p t t d D V ≐ zero := by
  have a := of_keepZero h
  exact .andI (mul_of_homTest a.andE₁) ((leftProduct_at _ _ _ _ _ _).eqSymm.eqTrans a.andE₂)

theorem outside_of (e : Γ ⊢[PRAAx] mul p t t d T V ≐ mul p t d d V B)
    (a : Γ ⊢[PRAAx] neg (mul p t t d D V ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 outsideTest V (filterData p t d T B D) ≐ zero) :=
  keepNonzero_of (homTest_of_mul e) (.impI (a.wk.impE ((leftProduct_at _ _ _ _ _ _).eqSymm.eqTrans .hyp0)))

theorem of_outside (h : Γ ⊢[PRAAx] neg (inst2 outsideTest V (filterData p t d T B D) ≐ zero)) :
    Γ ⊢[PRAAx] (mul p t t d T V ≐ mul p t d d V B) ⋏ neg (mul p t t d D V ≐ zero) := by
  have a := of_keepNonzero h
  exact .andI (mul_of_homTest a.andE₁)
    (.impI (a.andE₂.wk.impE ((leftProduct_at _ _ _ _ _ _).eqTrans .hyp0)))

theorem hom_partition (p t d T B D : PTm n) :
    Γ ⊢[PRAAx] homCount p t d T B ≐ insideCount p t d T B D + outsideCount p t d T B D :=
  (homCount_rank _ _ _ _ _).eqTrans (rank_partition _ _ _ _ _)

#print axioms hom_partition

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
