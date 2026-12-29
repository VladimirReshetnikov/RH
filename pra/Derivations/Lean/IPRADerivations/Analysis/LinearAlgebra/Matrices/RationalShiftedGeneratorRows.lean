import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGeneratorRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftedProductRows

/-! # Reducing the fixed-generator test to shifted diagonal sums

Compute the adjoint in the original metric, then extend the resulting
test by zero. This avoids any assumption that the ambient permutation
metric gives the original adjoint in the chosen coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra

open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (total subst_total)
open RationalInvariantSubspace (extension subst_extension)
open RationalMatrixAlgebra (matEq matMul identityMat subst_matEq subst_matMul subst_identityMat)
open RationalMetricTraceInequalities (powerTest subst_powerTest)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {q p d f Z a b B L G K T r B' L' G' K' T' s i k : PTm n}

def shiftedGeneratorAt (q p d f Z a b B L G K T r B' L' G' K' T' s i : PTm n) :=
  let N := total q p d f
  let m := r+s
  shiftedProductRows q p d f Z
    (extension B L (powerTest G K r i) (a*N) r) (extension B L T (a*N) r)
    (extension B' L' (powerTest G' K' s i) (b*N) s) (extension B' L' T' (b*N) s)
    a b (succ (((m*m)*(m*m))*two)) (m*m)

def shiftedGeneratorRows (q p d f Z a b B L G K T r B' L' G' K' T' s k : PTm n) :=
  Fm.all (le (var 0) (Syn.shift k) ⟶
    shiftedGeneratorAt (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift Z)
      (Syn.shift a) (Syn.shift b) (Syn.shift B) (Syn.shift L) (Syn.shift G) (Syn.shift K)
      (Syn.shift T) (Syn.shift r) (Syn.shift B') (Syn.shift L') (Syn.shift G') (Syn.shift K')
      (Syn.shift T') (Syn.shift s) (var 0))

ipra_subst shiftedGeneratorAt [subst_shiftedProductRows,subst_total,subst_extension,
  subst_powerTest,InductTactics.subst_two]
ipra_subst shiftedGeneratorRows [Syn.shift_subst,Syn.subst_shift,subst_shiftedGeneratorAt]

theorem shiftedGeneratorRows_at
    (rows : Γ ⊢[PRAAx] shiftedGeneratorRows q p d f Z a b B L G K T r B' L' G' K' T' s k)
    (hi : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] shiftedGeneratorAt q p d f Z a b B L G K T r B' L' G' K' T' s i := by
  ipra_elim rows at i with [hi] using [shiftedGeneratorRows,subst_shiftedGeneratorAt]

theorem generatorRows_of_shifted (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ret : Γ ⊢[PRAAx] matEq (matMul L B r (a*total q p d f) r) (identityMat r) r r)
    (ret' : Γ ⊢[PRAAx] matEq (matMul L' B' s (b*total q p d f) s) (identityMat s) s s)
    (rows : Γ ⊢[PRAAx] shiftedGeneratorRows q p d f Z a b B L G K T r B' L' G' K' T' s k) :
    let N := total q p d f
    let z := Simultaneous.args q p d f
    Γ ⊢[PRAAx] generatorRows Span.actions Span.actions q p d f Z G K T G' K' T' r s
      (RationalInvariantSubspace.data B L (a*N) r (data a N z))
      (RationalInvariantSubspace.data B' L' (b*N) s (data b N z)) k := by
  dsimp only [generatorRows]
  ipra_enter [hi] with [hq,hp,ret,ret',rows] using [subst_shiftedGeneratorRows,subst_generatorRowsAt,
    subst_matEq,subst_matMul,subst_identityMat,subst_total,Simultaneous.subst_args,subst_data,
    RationalInvariantSubspace.subst_data]
  exact slotProductRows_of_extension hq hp ret ret'
    (slotProductRows_of_shifted hq hp (shiftedGeneratorRows_at rows hi))

#print axioms shiftedGeneratorRows_at
#print axioms generatorRows_of_shifted

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
