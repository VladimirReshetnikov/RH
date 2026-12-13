import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryStep

/-! A bounded indexed family of integral matrices closed under a
transition X ↦ X+3DX. Each cell has its own integral orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr)
open SpreadCodedKroneckerDeterminant (isIntCell isIntCell_congr integerCells integerRow integerCells_at
  subst_integerCells subst_integerRow subst_isIntCell isIntCell_signed eq_signed_of_isIntCell)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_congr subst_signed)
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)

variable {A B D N X Y U V i j a b : PTm n}
local notation "triple" => signed (num 3) zero
variable {M T : PTm 2} {x L : PTm n}

def moves (M T : PTm 2) (x L N D : PTm n) :=
  let i := var (0 : Fin (n+1))
  let t := inst2 T i (Syn.shift x)
  Fm.all (lt i (Syn.shift L) ⟶
    (lt t (Syn.shift L) ⋏ integerCells (inst2 M i (Syn.shift x)) (Syn.shift N) ⋏
    incline (Syn.shift D) (Syn.shift N) (inst2 M t (Syn.shift x)) (inst2 M i (Syn.shift x))))

ipra_subst moves [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_integerCells,subst_incline]

theorem lookup (h : Γ ⊢[PRAAx] moves M T x L N D) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] lt (inst2 T i x) L ⋏ integerCells (inst2 M i x) N ⋏
      incline D N (inst2 M (inst2 T i x) x) (inst2 M i x) := by
  ipra_elim h at i with [hi] using [moves,subst_inst2,subst_integerCells,subst_incline]

def args (x D N a b : PTm n) := pairT x (pairT (pairT D N) (pairT a b))
ipra_subst args

def matrixObs (M : PTm 2) : PTm 3 :=
  let y := fstT (sndT (var 2))
  let z := sndT (sndT (var 2))
  cell (stage (fstT y) (sndT y) (var 0) (inst2 M (var 1) (fstT (var 2)))) (fstT z) (sndT z)

def advance (T : PTm 2) : PTm 2 := inst2 T (var 0) (fstT (var 1))

theorem matrixObs_at (M : PTm 2) (x D N a b j i : PTm n) :
    Γ ⊢[PRAAx] inst3 (matrixObs M) j i (args x D N a b) ≐
      cell (stage D N j (inst2 M i x)) a b := by
  ipra_eval [matrixObs,args,subst_cell,subst_stage,subst_inst2]
  have e : Γ ⊢[PRAAx] inst2 M i (fstT (args x D N a b)) ≐ inst2 M i x :=
    congrInst2 M (.eqRefl _) (fst_pair _ _)
  change Γ ⊢[PRAAx] cell (stage D N j (inst2 M i (fstT (args x D N a b)))) a b ≐ _
  ipra_rw [e] using [subst_cell,subst_stage]

theorem advance_at (T : PTm 2) (x D N a b i : PTm n) :
    Γ ⊢[PRAAx] inst2 (advance T) i (args x D N a b) ≐ inst2 T i x := by
  ipra_eval [advance,args,subst_inst2]
  exact congrInst2 T (.eqRefl i) (fst_pair _ _)

theorem observed_next (M T : PTm 2) (x D N a b j i : PTm n) :
    let u := args x D N a b
    Γ ⊢[PRAAx] inst3 (matrixObs M) j (inst2 (advance T) i u) u ≐
      cell (stage D N j (inst2 M (inst2 T i x) x)) a b := by
  refine (matrixObs_at _ _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [advance_at] using [subst_cell,subst_stage,subst_inst2]

#print axioms lookup
#print axioms matrixObs_at
#print axioms advance_at
#print axioms observed_next

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
