import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCellError
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedStandardMass

/-! # Comparing masses on two lattices without an auxiliary table

At a selected code on a scaled lattice, compare the weight with
the mass of its least conjugate on the original lattice. Both are
computed from the same samples. Selection is tested at the code's
own residue, so this comparison works for every target residue. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 26600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open PackedRectangle (pieceModulus subst_pieceModulus size subst_size pieceResidue subst_pieceResidue
  chartHit subst_chartHit cellMass subst_cellMass standardMass subst_standardMass
  orbitMinimum subst_orbitMinimum standardWeights orbitArgs subst_orbitArgs orbitWeight standardArgs
  subst_standardArgs standardOrbit_at)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalArithmetic (multiply)
open RationalFiniteSum (near subst_near sum_well_formed)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalSumConstants (multiply_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B K W : PTm 2}
  {p a m L x N y w T i r j X : PTm n}

def matchedCells (F G B K W : PTm 2) (p a m L x N y w i r T : PTm n) :=
  let P := Syn.shift p
  let A := Syn.shift a
  let M := Syn.shift m
  let z := fstT (Syn.shift r)
  let q := pieceModulus P A
  let X := pieceResidue P A M z (var 0)
  Fm.all (lt (var 0) (size q M M) ⟶
    chartHit F G B P A M (Syn.shift L) (Syn.shift x) X (Syn.shift i) (Syn.shift r) (var 0) ⟶
    near (cellMass K W P A M z (Syn.shift N) (Syn.shift y) (Syn.shift w) (var 0))
      (standardMass K W P A M (Syn.shift N) (Syn.shift y) (Syn.shift w)
        (orbitMinimum q M (var 0))) (Syn.shift T))

ipra_subst matchedCells [Syn.shift_subst,Syn.subst_shift,subst_size,subst_pieceModulus,
  subst_chartHit,subst_pieceResidue,subst_fstT,subst_near,subst_cellMass,subst_standardMass,
  subst_orbitMinimum]

theorem matchedCells.atIndex (e : Γ ⊢[PRAAx] matchedCells F G B K W p a m L x N y w i r T)
    (hj : Γ ⊢[PRAAx] lt j (size (pieceModulus p a) m m))
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x X i r j) :
    Γ ⊢[PRAAx] near (cellMass K W p a m (fstT r) N y w j)
      (standardMass K W p a m N y w (orbitMinimum (pieceModulus p a) m j)) T := by
  ipra_obtain ⟨mark,unit,key,piece,_⟩ := hit
  have own : Γ ⊢[PRAAx] chartHit F G B p a m L x (pieceResidue p a m (fstT r) j) i r j :=
    .andI mark (.andI unit (.andI key (.andI piece (.eqRefl _))))
  ipra_elim e at j with [hj,own] using [matchedCells,subst_size,subst_pieceModulus,subst_chartHit,
    subst_pieceResidue,subst_fstT,subst_near,subst_cellMass,subst_standardMass,subst_orbitMinimum]

theorem standard_value (K W : PTm 2) (p a m N y w j : PTm n) :
    Γ ⊢[PRAAx] multiply scalarOne (inst2 (orbitWeight (standardWeights K W)) j
        (orbitArgs (pieceModulus p a) m (standardArgs p a m N y w))) ≐
      standardMass K W p a m N y w (orbitMinimum (pieceModulus p a) m j) :=
  ipra_chain [multiply_congr (.eqRefl scalarOne) (standardOrbit_at K W p a m N y w j),
    multiply_commutative _ _,multiply_one_right _ (sum_well_formed _ _ _)]

theorem matchedCells.error (X : PTm n) (e : Γ ⊢[PRAAx] matchedCells F G B K W p a m L x N y w i r T) :
    Γ ⊢[PRAAx] cellError F (orbitWeight (standardWeights K W)) G B K W p a m L x N y w
      (orbitArgs (pieceModulus p a) m (standardArgs p a m N y w)) scalarOne X i r T := by
  unfold cellError
  ipra_enter [hj,hit] with [e] using [subst_matchedCells,subst_size,subst_pieceModulus,subst_chartHit,
    subst_near,subst_cellMass,subst_fstT,RationalArithmetic.subst_multiply,subst_inst2,subst_scalarOne,
    subst_orbitArgs,subst_standardArgs]
  exact near.congr (.eqRefl _) (standard_value K W _ _ _ _ _ _ _).eqSymm (matchedCells.atIndex e hj hit)

#print axioms matchedCells.atIndex
#print axioms standard_value
#print axioms matchedCells.error

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
