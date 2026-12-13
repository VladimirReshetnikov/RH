import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryFinite
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSampleCM

/-! A single trit records a signed entry modulo three. Matching trits
give an explicit integer quotient of the difference. -/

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

def numOf (x : PTm n) := numeratorOf (fstT x)
def raw (x : PTm n) := (numOf x).pos + two * (numOf x).neg
def trit (x : PTm n) := rem (raw x) (num 3)
def delta (x y : PTm n) :=
  signed (quo (raw x) (num 3) + (numOf y).neg) (quo (raw y) (num 3) + (numOf x).neg)

ipra_subst numOf [subst_numeratorOf]
ipra_subst raw [numOf,numeratorOf]
ipra_subst trit [subst_raw]
ipra_subst delta [subst_raw,subst_signed,numOf,numeratorOf]

theorem read_rule (u : Γ ⊢[PRAAx] isIntCell U) (v : Γ ⊢[PRAAx] isIntCell V)
    (a : Γ ⊢[PRAAx] isIntCell A)
    (h : Γ ⊢[PRAAx] qsub U V ≐ qmul triple A) :
    Γ ⊢[PRAAx] ZT.eq (numOf U) (numOf V + ZT.ofNat (num 3)*numOf A) := by
  have e := (qsub_congr (eq_signed_of_isIntCell u) (eq_signed_of_isIntCell v)).eqTrans
    ((qadd_congr (.eqRefl _) (signed_neg _ _)).eqTrans (signed_add _ _ _ _))
  have f := (qmul_congr (.eqRefl triple) (eq_signed_of_isIntCell a)).eqTrans (signed_mul _ _ _ _)
  have w := SpreadNeighborDeterminantDivisor.signed_balance (e.eqSymm.eqTrans (h.eqTrans f))
  change Γ ⊢[PRAAx] (numOf U).pos + ((numOf V).neg + (num 3 * (numOf A).neg + zero * (numOf A).pos)) ≐
    (numOf V).pos + (num 3 * (numOf A).pos + zero * (numOf A).neg) + (numOf U).neg
  ipra_lc [numOf] natEq w

theorem read_eq (u : Γ ⊢[PRAAx] isIntCell U) (v : Γ ⊢[PRAAx] isIntCell V)
    (h : Γ ⊢[PRAAx] ZT.eq (numOf U) (numOf V)) :
    Γ ⊢[PRAAx] U ≐ V :=
  (eq_signed_of_isIntCell u).eqTrans ((signed_congr h).eqTrans (eq_signed_of_isIntCell v).eqSymm)

theorem trit_lt (x : PTm n) : Γ ⊢[PRAAx] lt (trit x) (num 3) :=
  (div_mod_at (x := raw x) (.eqRefl (num 3))).andE₂

theorem delta_exact (u : Γ ⊢[PRAAx] isIntCell U) (v : Γ ⊢[PRAAx] isIntCell V)
    (h : Γ ⊢[PRAAx] trit U ≐ trit V) :
    Γ ⊢[PRAAx] qsub U V ≐ qmul triple (delta U V) := by
  have e := (div_mod_at (Γ := Γ) (x := raw U) (.eqRefl (num 3))).andE₁
  have f := (div_mod_at (x := raw V) (Γ := Γ) (.eqRefl (num 3))).andE₁
  refine (qsub_congr (eq_signed_of_isIntCell u) (eq_signed_of_isIntCell v)).eqTrans ?_
  refine (qadd_congr (.eqRefl _) (signed_neg _ _)).eqTrans ((signed_add _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans (signed_congr ?_) (signed_mul _ _ _ _).eqSymm
  unfold trit at h
  ipra_lc [raw,numOf] natEq e - natEq f + natEq h

#print axioms read_rule
#print axioms read_eq
#print axioms trit_lt
#print axioms delta_exact

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
