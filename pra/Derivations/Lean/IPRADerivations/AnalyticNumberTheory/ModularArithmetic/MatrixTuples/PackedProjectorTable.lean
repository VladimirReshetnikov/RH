import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPolynomialDepth
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectorScaling

/-! # Building integral split tables from rational projectors

For each prefix matrix the input gives a rational polynomial and
its trace rank. Scaling by the common prime power produces the
integral coefficients and the scaled trace test required at every
representative. The exponent can be increased arbitrarily. -/

set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 23200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalMatrixHorner (projectorTest subst_projectorTest scaled_coefficientsIntegral)
open RationalSignedInteger (natCode subst_natCode)
open RationalSumLinearity (scaledBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m L x i : PTm n}

def projectorRow (F G B : PTm 2) (p m x i : PTm n) :=
  let b := inst2 B i x
  let r := sndT (sndT b)
  let A := inst2 G i x
  integralRect p A m m ⋏ le one r ⋏ lt r m ⋏
    projectorTest F A m (fstT b) (fstT (sndT b)) (natCode one) (natCode r)

def projectorTable (F G B : PTm 2) (p m L x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    projectorRow F G B (Syn.shift p) (Syn.shift m) (Syn.shift x) (var 0))

ipra_subst projectorRow [subst_integralRect,subst_projectorTest,subst_inst2,subst_fstT,subst_sndT,
  subst_natCode]
ipra_subst projectorTable [Syn.shift_subst,Syn.subst_shift,subst_projectorRow]

theorem projectorRow.scale (hp : Γ ⊢[PRAAx] prime p)
    (depth : Γ ⊢[PRAAx] le (tableDepth F G B p m L x) a) (hi : Γ ⊢[PRAAx] lt i L)
    (h : Γ ⊢[PRAAx] projectorRow F G B p m x i) :
    Γ ⊢[PRAAx] splitRow (scaledBody F) (originalMatrices G) (scaledParameters B)
      p a m L (pairT (natCode (pw p a)) x) i := by
  ipra_obtain ⟨integral,hr,small,test⟩ := h
  dsimp only [splitRow]
  ipra_rw [originalMatrices_at,scaledParameters_at] using [subst_splitOwner,subst_integralRect,subst_splitTest,
    subst_fstT,subst_sndT]
  ipra_rw* [fst_pair,snd_pair] using [subst_splitOwner,subst_splitTest,subst_fstT,subst_sndT]
  exact .andI integral (.impI (.andI hr.wk (.andI small.wk
    (.andI (scaled_coefficientsIntegral hp (tableDepth.clears depth hi)).wk
      (projectorTest.scale (pw p a) test).wk))))

theorem projectorTable.scale (hp : Γ ⊢[PRAAx] prime p)
    (depth : Γ ⊢[PRAAx] le (tableDepth F G B p m L x) a)
    (h : Γ ⊢[PRAAx] projectorTable F G B p m L x) :
    Γ ⊢[PRAAx] splitTable (scaledBody F) (originalMatrices G) (scaledParameters B)
      p a m L (pairT (natCode (pw p a)) x) := by
  unfold splitTable
  ipra_enter [hi] with [hp,depth] using [Fermat.subst_prime,subst_tableDepth,subst_splitRow,
    subst_pairT,subst_natCode,subst_ap2]
  exact projectorRow.scale hp depth hi (h.allOpen.wk.impE hi)

#print axioms projectorRow.scale
#print axioms projectorTable.scale

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
