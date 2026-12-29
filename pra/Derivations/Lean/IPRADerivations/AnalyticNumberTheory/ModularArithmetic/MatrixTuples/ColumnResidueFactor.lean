import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueSlot

/-! # A finite residue contribution at a tensor slot

The record contains the power, polynomial data, frame and diagonal
codes, outside operator, action parameters and left multiplier. The
reader for the polynomial and the reader for the operators remain
fixed across records. Only occupied pieces require an action. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size
open PackedRectangle
open RationalInnerInverse (inRows inRows_mul)
open RationalMatrixAlgebra
open RationalMatrixHorner (coefficientsIntegral subst_coefficientsIntegral)
open RationalTensorPower (tensorSlot subst_tensorSlot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V : PTm 2} {p m f j e : PTm n}

def residueRecord (a d y z W T O s u C : PTm n) :=
  pairT (pairT (pairT a d) (pairT y z)) (pairT (pairT W T) (pairT (pairT O s) (pairT u C)))

def residueValid (F V : PTm 2) (p m e : PTm n) :=
  let l := fstT e
  let h := fstT (sndT e)
  let r := sndT (sndT e)
  let a := fstT (fstT l)
  let d := sndT (fstT l)
  let y := fstT (sndT l)
  let z := sndT (sndT l)
  coefficientsIntegral F p d y ⋏
    (pieceOccupied F p a m d y z (fstT h) (sndT h) ≐ one ⟶
      pieceActs V p a m z (fstT h) (sndT h) (fstT (fstT r)) (sndT (fstT r)) (fstT (sndT r)))

def residueFactor (F V : PTm 2) (p m f B j l e : PTm n) :=
  let k := fstT e
  let h := fstT (sndT e)
  let r := sndT (sndT e)
  let A := residueSum F V p (fstT (fstT k)) m (sndT (fstT k)) (fstT (sndT k)) (sndT (sndT k))
    (fstT h) (sndT h) (fstT (fstT r)) (sndT (fstT r)) (fstT (sndT r))
  let M := Tuple.total p m one
  let N := pw M f*B
  matMul (sndT (sndT r)) (tensorSlot A M f B j) l N N

ipra_subst residueRecord
ipra_subst residueValid [subst_coefficientsIntegral,subst_pieceOccupied,subst_pieceActs,subst_fstT,subst_sndT]
ipra_subst residueFactor [subst_matMul,subst_tensorSlot,subst_residueSum,Tuple.subst_total,
  subst_ap2,subst_fstT,subst_sndT]

theorem residueFactor_rows (B l : PTm n) (hj : Γ ⊢[PRAAx] lt j f)
    (hf : Γ ⊢[PRAAx] field p m) (v : Γ ⊢[PRAAx] residueValid F V p m e) :
    let M := Tuple.total p m one
    let N := pw M f*B
    Γ ⊢[PRAAx] inRows (tensorSlot (radicalGram p m) M f B j)
      (residueFactor F V p m f B j l e) N N l :=
  inRows_mul _ l (residueSum_slot B hj hf v.andE₁ v.andE₂)

#print axioms residueFactor_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
