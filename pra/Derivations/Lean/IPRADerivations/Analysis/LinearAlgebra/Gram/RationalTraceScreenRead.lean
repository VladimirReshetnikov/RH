import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreen
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticeMotions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairContributions

/-! # Read the two original motions of a screened pair

The row and column programs recover the motions from the same term
indices as the amplitudes. Both see the same three dimensions even
though the two indices may differ. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra
open RationalTailSystem (subst_fieldProbes)

namespace RationalIntegralPlane

ipra_subst flagCharacters [subst_fieldProbes,subst_matMul,subst_inclusions]

end RationalIntegralPlane

namespace PairedDiscriminants.TraceScreen

open LeanProofs.IPRA.Foundations.FilteredTriples (row col out)
open MomentParameters (readField readField_at rowValues shared shared_at)
open RationalIntegralPlane (flagCharacters subst_flagCharacters)
open RationalMatrixFamilies.PairScan (contribution parameters)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def base : PTm 2 := fstT (sndT (sndT (sndT (var 1))))

def diagram (d : TraceDiagram 2) (K : PTm 2) :=
  {d with g := readField K (row K) base}

def pair (K X A : PTm 2) : TraceDiagram.LatticePair 2 :=
  ⟨readField K (row K) blocks, A, readField K (row K) X, readField K (col K) X⟩

theorem base_at (i j a m g t f y : PTm n) :
    Γ ⊢[PRAAx] inst2 base j (pairT i (input a m g t f y)) ≐ g := by
  ipra_eval [base,input,header]

theorem read_character (K side X F : PTm 2) (w M B H m z a g t f y v cfg k level N x : PTm n) :
    let p := input a m g t f y
    let u := parameters M B H m z p v cfg (rowValues k f level N x)
    let G := inst2 (readField K (row K) base) w u
    let T := inst2 (readField K (row K) blocks) w u
    let h := two*inst2 (sndT (fstT shared)) w u
    (Γ ⊢[PRAAx] neg (matEq (contribution (screened X F) K side w u p) (zeroMat m m) m m)) →
    (Γ ⊢[PRAAx] flagCharacters (inst2 (readField K side X) w u) G (G+one+(T+T)) T h) := by
  intro p u G T h nz
  have read := fun field => readField_at (Γ := Γ) K (row K) field w M B H m z p v
    (pairT cfg (rowValues k f level N x))
  have hg : Γ ⊢[PRAAx] G ≐ g := (read base).eqTrans (base_at _ _ _ _ _ _ _ _)
  have ht : Γ ⊢[PRAAx] T ≐ t := (read blocks).eqTrans (blocks_at _ _ _ _ _ _ _ _)
  have hf : Γ ⊢[PRAAx] inst2 (sndT (fstT shared)) w u ≐ f := by
    have e := shared_at (Γ := Γ) w M B H m z p v cfg k f level N x
    simpa only [inst2,subst_fstT,subst_sndT] using
      (congrSnd ((congrFst e).eqTrans (fst_pair _ _))).eqTrans (snd_pair _ _)
  have hx : Γ ⊢[PRAAx] inst2 (readField K side X) w u ≐
      inst2 X (inst2 side w u) (pairT (inst2 (out K) w u) p) :=
    readField_at K side X w M B H m z p v (pairT cfg (rowValues k f level N x))
  unfold h
  ipra_rw [hg,ht,hf,hx] using [subst_flagCharacters]
  exact (surviving nz).andE₁

#print axioms read_character

end PairedDiscriminants.TraceScreen
end LeanProofs.IPRA.Analysis
