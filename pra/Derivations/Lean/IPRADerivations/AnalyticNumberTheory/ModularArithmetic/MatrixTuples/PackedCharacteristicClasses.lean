import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSignatureGrouping
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSignatureInvariance
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTracesFromCoefficients
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalGroupingRefinement

/-! # Grouping local terms first by characteristic polynomial

Each term has a local matrix and a class number. One integral
representative per class suffices to determine the signature index
of every member. Different classes may have identical indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalCharacteristicVariation (sameCharacteristic subst_sameCharacteristic)
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalFiberSum (refinesGrouping grouped regroup)
open FiniteInjectionInverse (liftedBody lifted_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K C R : PTm 2} {p m N M u : PTm n}

def characteristicClasses (K C R : PTm 2) (p m N M u : PTm n) :=
  let i := var 0
  let k := inst2 C i (Syn.shift u)
  let X := inst2 K i (Syn.shift u)
  let Y := inst2 R k (Syn.shift u)
  let P := Syn.shift p
  let D := Syn.shift m
  Fm.all (lt i (Syn.shift N) ⟶ lt k (Syn.shift M) ⋏
    integralRect P X D D ⋏ integralRect P Y D D ⋏ sameCharacteristic X Y D)

ipra_subst characteristicClasses [Syn.subst_shift,Syn.shift_subst,subst_inst2,
  subst_integralRect,subst_sameCharacteristic]

def classTag (C : PTm 2) : PTm 2 :=
  inst2 C (var 0) (sndT (sndT (fstT (var 1))))

theorem classTag_at (C : PTm 2) (p a m h L z u w i : PTm n) :
    Γ ⊢[PRAAx] inst2 (classTag C) i (pairT (filterArgs p a m h L z u) w) ≐ inst2 C i u := by
  ipra_eval! [classTag,filterArgs,subst_inst2]

theorem characteristicClasses.refines (G : PTm 2) (a h L z w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (c : Γ ⊢[PRAAx] characteristicClasses K C R p m N M u) :
    Γ ⊢[PRAAx] refinesGrouping (classTag C) (signatureTag G K) (liftedBody (signatureTag G R))
      N M (pairT (filterArgs p a m h L z u) w) := by
  unfold refinesGrouping
  ipra_enter [hi] with [hp,hm] using [Fermat.subst_prime,subst_inst2,subst_filterArgs,subst_pairT]
  ipra_scope i sh Δ shifting [p,a,m,h,L,z,u,w]
  ipra_obtain ⟨bound,ia,ib,polys⟩ := c.allOpen.wk.impE hi
  have e := classTag_at (Γ := Δ) C p' a' m' h' L' z' u' w' i
  refine .andI (lt_congr e.eqSymm (.eqRefl _) bound) ?_
  ipra_rw [e,lifted_at,signatureTag_at,signatureTag_at] using [subst_inst2]
  exact signatureIndex.eq_of_traces _ _ _ _ _ hp hm ia ib (sameCharacteristic.traces polys)

theorem characteristicClasses.regroup (G W : PTm 2) (a h L z w j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (c : Γ ⊢[PRAAx] characteristicClasses K C R p m N M u) :
    let y := pairT N (pairT (filterArgs p a m h L z u) w)
    Γ ⊢[PRAAx] inst2 (signatureSums G K W) j y ≐
      inst2 (grouped (liftedBody (signatureTag G R)) (grouped (classTag C) (tagWeight W)))
        j (pairT M y) :=
  RationalFiberSum.regroup _ j (characteristicClasses.refines G a h L z w hp hm c)

#print axioms classTag_at
#print axioms characteristicClasses.refines
#print axioms characteristicClasses.regroup

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
