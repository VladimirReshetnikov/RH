import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPhaseDyadicPrograms
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOmittedPermutation

/-! # Simultaneously move the sample and the discarded row

Only the total discarded weight at a sample enters its phase test.
The permutation of the original rows may depend on that sample.
This permits cancellation between different nonzero rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic.Dyadic

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat)
open RationalCyclicShift (advance subst_advance)
open RationalDivision (rationalEq_of_eq)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalGreedySubspaceSelection (matSum)
open RationalMatrixAlgebra
open RationalMatrixFamilies

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A C W p q B M K F E G X Y T V D : PTm 2} {I J b m z : PTm n}

def exchange (A C W p q K F E G X Y T : PTm 2) (I J b m z j : PTm n) :=
  let a := inst2 (jump (var 1) K F E) zero z
  transfers A C W p q I j (advance J a j) z (pairT j z) ⋏
    neg (rem (inst2 F zero z) J ≐ rem (inst2 E zero z) J) ⋏
    baseAction G X Y T (nextSample (var 1) K F E) b m z z j

ipra_subst exchange [subst_transfers,subst_inst2,subst_advance,neg,rem,subst_baseAction]

def exchanges (A C W p q K F E G X Y T : PTm 2) (I J b m z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    neg (rationalEq (weightAt (aggregate (omitWeights A C W)) (Syn.shift I) (var 0) (Syn.shift z))
      scalarZero) ⟶
    exchange A C W p q K F E G X Y T (Syn.shift I) (Syn.shift J) (Syn.shift b)
      (Syn.shift m) (Syn.shift z) (var 0))

ipra_subst exchanges [Syn.shift_subst,Syn.subst_shift,neg,subst_rationalEq,subst_weightAt,
  subst_scalarZero,subst_exchange]

def samples (G X Y B K M F E : PTm 2) :=
  products G (character X B (half K) M F) (character Y B (half K) M E)

theorem exchange_zero (rows : Γ ⊢[PRAAx] inst2 B zero z ≐ b)
    (cols : Γ ⊢[PRAAx] inst2 M zero z ≐ m)
    (size : Γ ⊢[PRAAx] inst2 (length (var 1) K) zero z ≐ J)
    (law : Γ ⊢[PRAAx] exchanges A C W p q K F E G X Y T I J b m z) :
    Γ ⊢[PRAAx] matEq (sumAt (aggregate (omitWeights A C W)) (samples G X Y B K M F E)
      I J m z (data b (pw two (inst2 K zero z)) m z)) (zeroMat m m) m m := by
  let R : PTm 2 := var 1
  have read : Γ ⊢[PRAAx] inst2 R zero z ≐ z := .eqRefl _
  have steps := law.allOpen
  refine row_zero (moves_of_cyclic (A := jump R K F E) (T := T) (i := increment R K F E)
    size (.eqRefl _) ?_ ?_)
  · unfold constantOnShift
    ipra_enter [hj,nz] using [neg,subst_rationalEq,subst_weightAt,subst_scalarZero,
      subst_advance,subst_inst2]
    exact rationalEq_of_eq (transfer_total (((steps.wk.wk.impE hj).impE nz).andE₁))
  ipra_enter [hj,nz] with [read,rows,cols,size] using [neg,subst_rationalEq,subst_weightAt,
    subst_scalarZero,subst_phaseMove,subst_inst2,pw,two,one]
  have test := ((steps.wk.wk.impE hj).impE nz).andE₂
  refine move read rows cols ?_ test.andE₂
  ipra_rw [size] using [neg,rem]
  exact test.andE₁

theorem cancel_omitted (rows : Γ ⊢[PRAAx] inst2 B zero z ≐ b)
    (cols : Γ ⊢[PRAAx] inst2 M zero z ≐ m)
    (size : Γ ⊢[PRAAx] inst2 (length (var 1) K) zero z ≐ J)
    (width : Γ ⊢[PRAAx] widths D I z m)
    (raw : Γ ⊢[PRAAx] agrees V (rowTotals (distributed W (samples G X Y B K M F E))) I z
      (totalsData J m (weightsData m z (data b (pw two (inst2 K zero z)) m z))) m)
    (law : Γ ⊢[PRAAx] exchanges A C W p q K F E G X Y T I J b m z) :
    Γ ⊢[PRAAx] matEq (matSum (omitAt A C D V) I z m) (zeroMat m m) m m :=
  matEq_trans (sum_aggregate (omitted_rows A C width raw)) (exchange_zero rows cols size law)

#print axioms exchange_zero
#print axioms cancel_omitted

end LeanProofs.IPRA.Analysis.RationalNegacyclic.Dyadic
