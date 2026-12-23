import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKernelImageIndex
import IPRADerivations.Foundations.FilteredInverse

/-! # Counting invariant images killed by a rectangular matrix

Filter the ambient list by the product with a representative. The kernel
coordinate maps enumerate this filtered list without any multiplicity
from the choice of a basis.
-/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages

open_ipra exports
open Primes (prime)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank retractsVia rank_eq_via keepsAll rank_of_all one_kept)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p l d j U B m W Y i : PTm n}

def mapData (p l k d j U S B V : PTm n) :=
  pairT (data p k d j S B) (pairT l (pairT U V))

def killData (p m l d j Y U B : PTm n) := pairT (data p l d j U B) (pairT m Y)

ipra_subst mapData [subst_data]
ipra_subst killData [subst_data]

def mapCode : PTm 2 :=
  let u := fstT (fstT (var 1))
  let v := sndT (fstT (var 1))
  let w := sndT (var 1)
  mapIndex (fstT (fstT u)) (fstT w) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (fstT (sndT w)) (fstT v) (sndT v) (sndT (sndT w)) (var 0)

def killTest : PTm 2 :=
  let u := fstT (fstT (var 1))
  let v := sndT (fstT (var 1))
  let w := sndT (var 1)
  let p := fstT (fstT u)
  let l := sndT (fstT u)
  let d := fstT (sndT u)
  let j := sndT (sndT u)
  eqb (mul p (fstT w) l (d*j) (sndT w) (representative p l d j (fstT v) (sndT v) (var 0))) zero

theorem mapCode_at (p l k d j U S B V i : PTm n) :
    Γ ⊢[PRAAx] inst2 mapCode i (mapData p l k d j U S B V) ≐ mapIndex p l k d j U S B V i := by
  ipra_eval [mapCode,mapData,data,subst_mapIndex]

theorem killTest_at (p m l d j Y U B i : PTm n) :
    Γ ⊢[PRAAx] inst2 killTest i (killData p m l d j Y U B) ≐
      eqb (mul p m l (d*j) Y (representative p l d j U B i)) zero := by
  ipra_eval [killTest,killData,data,subst_mul,subst_representative]

theorem killed_of_test (h : Γ ⊢[PRAAx] neg (inst2 killTest i (killData p m l d j Y U B) ≐ zero)) :
    Γ ⊢[PRAAx] mul p m l (d*j) Y (representative p l d j U B i) ≐ zero :=
  eq_of_eqb_ne (.impI (h.wk.impE ((killTest_at _ _ _ _ _ _ _ _ _).eqTrans .hyp0)))

theorem test_of_killed (h : Γ ⊢[PRAAx] mul p m l (d*j) Y (representative p l d j U B i) ≐ zero) :
    Γ ⊢[PRAAx] neg (inst2 killTest i (killData p m l d j Y U B) ≐ zero) := by
  have e := (killTest_at _ _ _ _ _ _ _ _ _).eqTrans (eqb_of_eq h)
  exact .impI (one_ne_zero _ (e.wk.eqSymm.eqTrans .hyp0))

theorem restrict_images (d j B : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] mul p m m l W Y ≐ mul p m l l Y U) :
    let k := nullity p m l Y
    let S := kernelAction p m l Y U
    let V := kernelBasis p m l Y
    Γ ⊢[PRAAx] retractsVia killTest one mapCode mapCode (count p l d j U B) (count p k d j S B)
      (killData p m l d j Y U B) zero
      (mapData p k l d j S U B (frameInverse p l k V)) (mapData p l k d j U S B V) := by
  dsimp only
  unfold retractsVia
  ipra_enter [hi,ok] with [hp,e] using
    [subst_count,subst_mapData,subst_killData,subst_kernelAction,subst_kernelBasis,
     subst_frameInverse,subst_nullity,subst_mul]
  have r := to_kernel hp e hi (killed_of_test ok)
  ipra_rw [mapCode_at] using [subst_inst2]
  exact .andI r.andE₁ (.andI (one_kept _ _) ((mapCode_at _ _ _ _ _ _ _ _ _ _).eqTrans r.andE₂))

theorem extend_images (d j B : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] mul p m m l W Y ≐ mul p m l l Y U) :
    let k := nullity p m l Y
    let S := kernelAction p m l Y U
    let V := kernelBasis p m l Y
    Γ ⊢[PRAAx] retractsVia one killTest mapCode mapCode (count p k d j S B) (count p l d j U B)
      zero (killData p m l d j Y U B)
      (mapData p l k d j U S B V) (mapData p k l d j S U B (frameInverse p l k V)) := by
  dsimp only
  unfold retractsVia
  ipra_enter [hi,_ok] with [hp,e] using
    [subst_count,subst_mapData,subst_killData,subst_kernelAction,subst_kernelBasis,
     subst_frameInverse,subst_nullity,subst_mul]
  have r := from_kernel hp e hi
  ipra_rw [mapCode_at] using [subst_inst2]
  exact .andI r.andE₁ (.andI (test_of_killed r.andE₂.andE₁)
    ((mapCode_at _ _ _ _ _ _ _ _ _ _).eqTrans r.andE₂.andE₂))

def killedCount (p m l d j Y U B : PTm n) :=
  rank killTest (count p l d j U B) (killData p m l d j Y U B)

ipra_subst killedCount [rank,subst_count,subst_killData]

theorem count_killed (d j B : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] mul p m m l W Y ≐ mul p m l l Y U) :
    Γ ⊢[PRAAx] killedCount p m l d j Y U B ≐ count p (nullity p m l Y) d j (kernelAction p m l Y U) B := by
  have all : Γ ⊢[PRAAx] keepsAll one (count p (nullity p m l Y) d j (kernelAction p m l Y U) B) zero := by
    unfold keepsAll
    ipra_enter [_hi] using [subst_count,subst_nullity,subst_kernelAction]
    exact one_kept _ _
  exact (rank_eq_via (restrict_images d j B hp e) (extend_images d j B hp e)).eqTrans
    (rank_of_all all (le_refl _))

#print axioms mapCode_at
#print axioms killTest_at
#print axioms killed_of_test
#print axioms test_of_killed
#print axioms restrict_images
#print axioms extend_images
#print axioms count_killed

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages
