import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCharacteristicClasses
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalGroupingCongruence

/-! # Passing a class comparison to all local signatures

Replace each class by its total weight on a chosen representative.
In particular, classwise cancellation survives every signature test,
including collisions and rejection. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalFiberSum (grouped grouped_congr grouped_zero)
open RationalGaussianEmbedding (scalarZero)
open FiniteInjectionInverse (lifted_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K C R W V : PTm 2}
  {p a m h L z N M u w v : PTm n}

def classWeights (C W : PTm 2) : PTm 2 := grouped (classTag C) (tagWeight W)

theorem characteristicClasses.replace (G : PTm 2) (j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (c : Γ ⊢[PRAAx] characteristicClasses K C R p m N M u)
    (rows : let x := pairT N (pairT (filterArgs p a m h L z u) w)
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
        inst2 (classWeights C W) (var 0) (Syn.shift x) ≐ inst2 V (var 0) (Syn.shift v))) :
    let f := filterArgs p a m h L z u
    Γ ⊢[PRAAx] inst2 (signatureSums G K W) j (pairT N (pairT f w)) ≐
      inst2 (signatureSums G R V) j (pairT M (pairT f v)) := by
  refine (characteristicClasses.regroup G W a h L z w j hp hm c).eqTrans ?_
  apply grouped_congr
  ipra_enter [hi] using [subst_inst2,subst_pairT,subst_filterArgs]
  refine .andI ?_ ?_
  · ipra_rw [lifted_at,signatureTag_at,signatureTag_at]
  · ipra_rw [tagWeight_at]
    have e := rows.allOpen.wk.impE hi
    simpa only [classWeights,Syn.shift,subst_pairT,subst_filterArgs] using e

theorem characteristicClasses.cancel (G : PTm 2) (j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (c : Γ ⊢[PRAAx] characteristicClasses K C R p m N M u)
    (rows : let x := pairT N (pairT (filterArgs p a m h L z u) w)
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
        inst2 (classWeights C W) (var 0) (Syn.shift x) ≐ scalarZero)) :
    let x := pairT N (pairT (filterArgs p a m h L z u) w)
    Γ ⊢[PRAAx] inst2 (signatureSums G K W) j x ≐ scalarZero :=
  (characteristicClasses.regroup G W a h L z w j hp hm c).eqTrans (grouped_zero _ j rows)

#print axioms characteristicClasses.replace
#print axioms characteristicClasses.cancel

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
