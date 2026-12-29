import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConstantMatrixAverage

/-! # Averaging the translated tests over all shear labels

The fixed piece determines the size of the rectangular label space.
One simultaneous action hypothesis suffices for all the labels.
The resulting average equals the unshifted trace sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1760000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalGreedySubspaceSelection (matAvg subst_matAvg)
open RationalMatrixAlgebra
open RationalMatrixAverages (constantMatrices matAvg_constant)
open RationalMatrixHorner (coefficientsIntegral subst_coefficientsIntegral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V : PTm 2}
  {p a m d y z W T i R s u O : PTm n}

def pieceLabelCount (p a m z : PTm n) :=
  let b := shearCandidateWidth p a (a+one) m z
  size p b (monus m b)

def pieceActs (V : PTm 2) (p a m z W T O s u : PTm n) :=
  let G := pieceUnit (Syn.shift p) (Syn.shift a) (Syn.shift m) (Syn.shift z)
    (Syn.shift W) (Syn.shift T) (var 0)
  Fm.all (lt (var 0) (pieceLabelCount (Syn.shift p) (Syn.shift a) (Syn.shift m) (Syn.shift z)) ⟶
    actsByUnit V (pieceModulus (Syn.shift p) (Syn.shift a)) (Syn.shift m) G (Syn.shift s) (Syn.shift u) ⋏
    RationalCyclicAction.commutes (Syn.shift O) (inst2 V G (Syn.shift u)) (Syn.shift s))

def translatedSum (F V J : PTm 2) : PTm 2 :=
  let c := fstT (var 1)
  let l := fstT c
  let h := fstT (sndT c)
  let r := sndT (sndT c)
  let q := fstT (fstT l)
  let a := sndT (fstT l)
  let m := fstT (sndT l)
  let z := sndT (fstT h)
  pieceSum F V J q a m (sndT (sndT l)) (fstT (fstT h)) z
    (fstT (sndT h)) (sndT (sndT h)) (pieceShift q a m z (var 0))
    (fstT r) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (fstT (sndT r)) (sndT (sndT r))

def pieceAverage (F V J : PTm 2) (p a m d y z W T O s u t x : PTm n) :=
  matAvg (translatedSum F V J) (pieceLabelCount p a m z)
    (pairT (pieceData p a m d y z W T O t x) (pairT s u)) t

ipra_subst pieceLabelCount [subst_size,subst_shearCandidateWidth,subst_ap2]
ipra_subst pieceActs [Syn.shift_subst,Syn.subst_shift,subst_pieceUnit,subst_pieceLabelCount,
  subst_actsByUnit,subst_pieceModulus,RationalCyclicAction.subst_commutes,subst_inst2]
ipra_subst pieceAverage [subst_matAvg,subst_pieceLabelCount,subst_pieceData,subst_pairT]

theorem pieceLabelCount_pos (a m z : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le one (pieceLabelCount p a m z) :=
  pw_one_le (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) _

theorem pieceActs_at (h : Γ ⊢[PRAAx] pieceActs V p a m z W T O s u)
    (hr : Γ ⊢[PRAAx] lt R (pieceLabelCount p a m z)) :
    let G := pieceUnit p a m z W T R
    Γ ⊢[PRAAx] actsByUnit V (pieceModulus p a) m G s u ⋏ RationalCyclicAction.commutes O (inst2 V G u) s := by
  ipra_elim h at R with [hr] using [pieceActs,subst_pieceLabelCount,subst_actsByUnit,subst_pieceModulus,
    subst_pieceUnit,RationalCyclicAction.subst_commutes,subst_inst2]

theorem translatedSum_at (F V J : PTm 2) (p a m d y z W T O s u t x R : PTm n) :
    Γ ⊢[PRAAx] inst2 (translatedSum F V J) R (pairT (pieceData p a m d y z W T O t x) (pairT s u)) ≐
      pieceSum F V J p a m d y z W T (pieceShift p a m z R) O s u t x := by
  ipra_eval! [translatedSum,pieceData,subst_pieceSum,subst_pieceShift]

theorem pieceAverage_eq (J : PTm 2) (t x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] pieceClass F p a m d y z W T i)
    (v : Γ ⊢[PRAAx] pieceActs V p a m z W T O s u) :
    Γ ⊢[PRAAx] matEq (pieceAverage F V J p a m d y z W T O s u t x)
      (pieceSum F V J p a m d y z W T (unit p m) O s u t x) t t := by
  apply matAvg_constant (pieceLabelCount_pos a m z hp)
  unfold constantMatrices
  ipra_enter [hr] with [hp,hf,h,v] using [Fermat.subst_prime,subst_coefficientsIntegral,
    subst_pieceClass,subst_pieceActs,subst_pieceLabelCount,subst_inst2,subst_pieceData,subst_pairT,
    subst_matEq,subst_pieceSum,subst_unit]
  ipra_scope R sh Δ shifting [t,x]
  have b := pieceActs_at v hr
  exact matEq_trans (matEq_of_eq (translatedSum_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
    (matEq_symm (pieceSum_shift J t' x' hp hf h hr b.andE₁ b.andE₂))

#print axioms pieceLabelCount_pos
#print axioms pieceActs_at
#print axioms translatedSum_at
#print axioms pieceAverage_eq

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
