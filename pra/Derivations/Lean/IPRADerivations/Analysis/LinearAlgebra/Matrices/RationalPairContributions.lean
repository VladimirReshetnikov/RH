import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairScanRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairingNonzero

/-! # Both contributions at a retained pair are nonzero

Read the amplitude matrices using the original output and term indices.
Positivity in the filter suffices for both sides, for either mask. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (data count row col out subst_count subst_data)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalMatrixAlgebra
open RationalMetricTraceInequalities (nonzero_of_positive_pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {mix : Bool} {tag X g : PTm 2} {M B H s z y v x w : PTm n}

def contribution (X K side : PTm 2) (w a y : PTm n) :=
  inst2 X (inst2 side w a) (pairT (inst2 (out K) w a) y)

def nonzeroPair (X K : PTm 2) (w a y s : PTm n) :=
  neg (matEq (contribution X K (row K) w a y) (zeroMat s s) s s) ⋏
  neg (matEq (contribution X K (col K) w a y) (zeroMat s s) s s)

def nonzeroRows (X K : PTm 2) (J a y s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    nonzeroPair X K (var 0) (Syn.shift a) (Syn.shift y) (Syn.shift s))

ipra_subst contribution [subst_inst2,subst_pairT]
ipra_subst nonzeroPair [neg,subst_matEq,subst_contribution,subst_zeroMat]

theorem retained_nonzero
    (hw : Γ ⊢[PRAAx] lt w (count (filter mix tag X g) M B (payload H s z y v x))) :
    Γ ⊢[PRAAx] nonzeroPair X (filter mix tag X g) w (data M B (payload H s z y v x)) y s :=
  nonzero_of_positive_pairing (retained hw).andE₂.andE₂.andE₂.andE₂.andE₂

theorem nonzero_rows (mix : Bool) (tag X g : PTm 2) (M B H s z y v x : PTm n) :
    let K := filter mix tag X g
    let p := payload H s z y v x
    Γ ⊢[PRAAx] nonzeroRows X K (count K M B p) (data M B p) y s := by
  dsimp only [nonzeroRows]
  ipra_enter [hw] using [subst_count,subst_data,subst_payload,subst_nonzeroPair]
  exact retained_nonzero hw

#print axioms retained_nonzero
#print axioms nonzero_rows

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
