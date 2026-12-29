import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FramePrimitivePath
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalPrecision

/-! # Recognizing the local action at residue precision

Only the reduction of the action and the closing map at the prime
are involved in the path test. The exponent for comparing lattices
may be chosen independently. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 20500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (integralRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p m i x k B D R W r s a : PTm n}

def pathReduction (F : PTm 2) (p m i x k B D R W : PTm n) :=
  let V := basisColumn p m i one
  residualSteps F p m one V x k ⋏
    mul p m m one B V ≐ mul p m one one V D ⋏
    mul p m m m B R ≐ unit p m ⋏
    localPack p one m m W ≐ mul p m m m (raisedWord F p m i x k) B

ipra_subst pathReduction [subst_residualSteps,subst_basisColumn,subst_mul,subst_unit,
  subst_localPack,subst_raisedWord]

theorem pathReduction_nonzero (j : PTm n) (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] le one a)
    (hm : Γ ⊢[PRAAx] le two m) (hi : Γ ⊢[PRAAx] lt i m)
    (iw : Γ ⊢[PRAAx] integralRect p W m m)
    (path : Γ ⊢[PRAAx] pathReduction F p m i x k B D R W)
    (prim : Γ ⊢[PRAAx] le one (rem r p) ⋎ le one (rem s p)) :
    let Q := pw p a
    let Y := linearMatrix Q m r s (localPack p a m m W)
    Γ ⊢[PRAAx] neg (matrixPower p m (changeBase Q p m m Y) j ≐ zero) := by
  intro Q Y
  ipra_obtain ⟨steps,line,inv,red⟩ := path
  have eq := changeBase_linearMatrix m r s (localPack p a m m W) hp.andE₁
    (le_trans hp.andE₁ (le_base_pw ha)) (Common.dvd_pw p ha)
  have loc := (localPack_mod_prime hp ha iw).eqTrans red
  ipra_rw [eq,loc] using [subst_matrixPower,subst_linearMatrix]
  exact raisedWord_primitive_shift_ne_zero j hp hm hi steps line inv prim

#print axioms pathReduction_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
