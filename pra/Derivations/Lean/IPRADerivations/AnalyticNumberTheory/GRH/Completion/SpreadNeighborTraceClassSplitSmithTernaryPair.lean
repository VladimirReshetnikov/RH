import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryCM

/-! Encode the two ternary blocks as one bounded argument for
the isometry search. -/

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
open SpreadNeighborSplitChart (halfRank)
open SpreadNeighborSplitWeak (width)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable {p k q l t : PTm n}

open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_lt pair_fst pair_snd)

def pairSize (s e : PTm n) := size (halfRank s e) * size (halfRank s e)
def pairLabel (s e p k q l i : PTm n) :=
  let W := halfRank s e
  word W (realPart s e p k q l i) * size W + word W (imagPart s e p k q l i)

ipra_subst pairSize [subst_size,subst_halfRank]
ipra_subst pairLabel [subst_word,subst_size,subst_halfRank,subst_realPart,subst_imagPart]

theorem pair_bound (s e p k q l i : PTm n) :
    Γ ⊢[PRAAx] lt (pairLabel s e p k q l i) (pairSize s e) :=
  pair_lt (word_lt _ _) (word_lt _ _)

theorem unpack_label (u : Γ ⊢[PRAAx] lt U N) (v : Γ ⊢[PRAAx] lt V N)
    (h : Γ ⊢[PRAAx] X*N+U ≐ Y*N+V) : Γ ⊢[PRAAx] X ≐ Y ⋏ U ≐ V := by
  have b := Common.pos_of_one_le (le_trans (Common.one_le_succ _) u)
  exact .andI ((pair_fst b u).eqSymm.eqTrans ((congrAp2 quoF h (.eqRefl _)).eqTrans (pair_fst b v)))
    ((pair_snd b u).eqSymm.eqTrans ((congrAp2 remF h (.eqRefl _)).eqTrans (pair_snd b v)))

def pairArgs (s e p k q l : PTm n) := pairT (pairT s e) (pairT (pairT p k) (pairT q l))
ipra_subst pairArgs

def pairF : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  pairLabel (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (var 0)

def pairTestF : PTm 2 :=
  monus one (eqb (inst2 pairF (var 0) (sndT (var 1))) (fstT (var 1)))

def pairG : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  Search.mu pairTestF (isoCount (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c))
    (pairT (var 0) (var 1))

theorem pairF_at (s e p k q l i : PTm n) :
    Γ ⊢[PRAAx] inst2 pairF i (pairArgs s e p k q l) ≐ pairLabel s e p k q l i := by
  ipra_eval [pairF,pairArgs,subst_pairLabel]

theorem pairG_at (s e p k q l j : PTm n) :
    Γ ⊢[PRAAx] inst2 pairG j (pairArgs s e p k q l) ≐
      Search.mu pairTestF (isoCount s e p k q l) (pairT j (pairArgs s e p k q l)) := by
  ipra_eval [pairG,pairArgs,Search.mu,subst_isoCount]

theorem pairTestF_at (s e p k q l i j : PTm n) :
    Γ ⊢[PRAAx] inst2 pairTestF i (pairT j (pairArgs s e p k q l)) ≐
      monus one (eqb (pairLabel s e p k q l i) j) := by
  ipra_eval [pairTestF,pairF,pairArgs,subst_eqb,subst_pairLabel]

#print axioms pair_bound
#print axioms unpack_label
#print axioms pairF_at
#print axioms pairG_at
#print axioms pairTestF_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
