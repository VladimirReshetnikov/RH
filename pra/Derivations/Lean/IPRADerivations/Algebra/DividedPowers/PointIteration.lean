import IPRADerivations.Algebra.DividedPowers.OrdinaryAddition

/-! # A fixed pair of polynomials added repeatedly

Start with the pair (x,y). At iteration i the output is intended
to represent the multiple i+1. All operations truncate at length N. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def addPair (q F R S N a x y P : PTm n) :=
  pairT (addX q F R S N a x y (fstT P) (sndT P)) (addY q F R S N a x y (fstT P) (sndT P))
omit [Coefficients] in
ipra_subst addPair [subst_addX,subst_addY]

private def firstPair : PTm 1 := sndT (var 0)

private def nextPair : PTm 3 :=
  let b := fstT (var 2)
  let qF := fstT (fstT b)
  let RS := sndT (fstT b)
  let Na := sndT b
  let xy := sndT (var 2)
  addPair (fstT qF) (sndT qF) (fstT RS) (sndT RS) (fstT Na) (sndT Na) (fstT xy) (sndT xy) (var 1)

def pointIteration (q F R S N a x y i : PTm n) :=
  ap2 (rec2 firstPair nextPair) i (pairT (productData q F R S N a) (pairT x y))
omit [Coefficients] in
ipra_subst pointIteration [subst_ap2,subst_productData]

theorem point_iteration_zero (q F R S N a x y : PTm n) :
    Γ ⊢[PRAAx] pointIteration q F R S N a x y zero ≐ pairT x y := by
  refine (rec2_zero firstPair nextPair _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 firstPair (pairT (productData q F R S N a) (pairT x y)) ≐ _
  ipra_eval [inst1,firstPair]

theorem point_iteration_succ (q F R S N a x y i : PTm n) :
    Γ ⊢[PRAAx] pointIteration q F R S N a x y (succ i) ≐
      addPair q F R S N a x y (pointIteration q F R S N a x y i) := by
  refine (rec2_succ firstPair nextPair i _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 nextPair i (pointIteration q F R S N a x y i)
    (pairT (productData q F R S N a) (pairT x y)) ≐ _
  ipra_eval [nextPair,productData,subst_addPair]

#print axioms point_iteration_zero
#print axioms point_iteration_succ

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
