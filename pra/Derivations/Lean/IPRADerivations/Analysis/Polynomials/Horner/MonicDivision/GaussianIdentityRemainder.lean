import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianPolynomialTableBounds
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.GaussianTranslatedNonconstant
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarIdentityDeterminant
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.SpecializeTactic

/-! # Evaluating a polynomial matrix congruent to the identity

Divide each entry by a monic polynomial. If the remainders form
the constant identity matrix, the largest quotient bound controls
the whole matrix error at an approximate root. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Analysis.GaussianIdentityRemainder

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCharacteristicFactorBounds (entryDistances rowDistances)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianPolynomialDeterminantTerms (tableShape subst_tableShape cell cell_length subst_cell)
open GaussianPolynomialTableBounds (cost below subst_cost)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiberVandermonde (table table_lookup subst_table delta delta_canonical subst_delta)
open GaussianRationalHorner (evaluate qmul_canonical subst_evaluate)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalMonicReduction (reducedRemainder reducedQuotient reduction_evaluation
  constant constant_evaluation evaluate_congr subst_constant subst_reducedQuotient subst_reducedRemainder)
open GaussianRationalReciprocal (qone bound_congr bounded_product_one_right)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianScalarDeterminant (evaluatedTable evaluated_lookup subst_evaluatedTable)
open GaussianScalarIdentityDeterminant (identityTable identity_lookup subst_identityTable)
open GaussianTranslatedNonconstant (recode_eq)
open RationalDeterminantRemainder (horner)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F m A k d R z i j D : PTm n}

def quotientBody : PTm 3 :=
  let x := fstT (var 2)
  let y := sndT (var 2)
  reducedQuotient (fstT x) (cell (fstT y) (var 0) (var 1)) (sndT x) (sndT y)

def quotients (F m A k d : PTm n) := table quotientBody k k (pairT (pairT F m) (pairT A d))

def residualCost (F m A k d R : PTm n) := cost (quotients F m A k d) k R

def condition (F m A d i j : PTm n) :=
  reducedRemainder F (cell A i j) m d ≐ constant (delta i j) m

def line (F m A k d i : PTm n) := Fm.all (lt (var 0) (Syn.shift k) ⟶
  condition (Syn.shift F) (Syn.shift m) (Syn.shift A) (Syn.shift d) (Syn.shift i) (var 0))

def identityMod (F m A k d : PTm n) := Fm.all (lt (var 0) (Syn.shift k) ⟶
  line (Syn.shift F) (Syn.shift m) (Syn.shift A) (Syn.shift k) (Syn.shift d) (var 0))

ipra_subst quotients
ipra_subst residualCost
ipra_subst condition
ipra_subst line [Syn.subst_shift,Syn.shift_subst]
ipra_subst identityMod [Syn.subst_shift,Syn.shift_subst]

theorem quotient_cell (F m A d : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (quotients F m A k d) i j ≐ reducedQuotient F (cell A i j) m d := by
  refine (table_lookup quotientBody k k _ i j hi hj).eqTrans ?_
  ipra_eval [quotientBody]

theorem cell_distance (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ succ m)
    (lead : Γ ⊢[PRAAx] entry F zero ≐ qone) (shape : Γ ⊢[PRAAx] tableShape A k d)
    (test : Γ ⊢[PRAAx] identityMod F m A k d) (rad : Γ ⊢[PRAAx] bounded z R one)
    (hD : Γ ⊢[PRAAx] le one D)
    (root : Γ ⊢[PRAAx] bounded (evaluate F z) one (succ (residualCost F m A k d R)*D))
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] distanceBounded (cell (evaluatedTable A k z) i j) (cell (identityTable k) i j) one D := by
  let B := quotients F m A k d
  let H := residualCost F m A k d R
  have den := Common.one_le_mul _ _ (Common.one_le_succ H) hD
  ipra_specialize test at i as row with [hi] using [identityMod]
  ipra_specialize row at j as eq with [hj] using [line]
  have rem := (evaluate_congr eq (.eqRefl z)).eqTrans ((constant_evaluation _ _ _).eqTrans
    (recode_eq _ (delta_canonical i j)))
  have e := (evaluated_lookup A k z i j hi hj).eqTrans
    ((reduction_evaluation F _ m d z hm len lead (cell_length _ _ _ _ _ shape hi hj)).eqTrans
      ((qadd_commutative _ _).eqTrans (qadd_congr rem
        (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (evaluate_congr
          (quotient_cell F m A d hi hj).eqSymm (.eqRefl z))))))
  have cap : Γ ⊢[PRAAx] bounded (evaluate (cell B i j) z) H one :=
    bounded_radius_mono_one (below B k R i j hi hj) (horner _ _ _ rad)
  have v := bounded_product_one_right den root cap
  have b := bound_congr (qadd_sub_cancel (delta i j) _ (qmul_canonical _ _)).eqSymm
    (one_mul _) (.eqRefl _) v
  refine distance_congr e.eqSymm (identity_lookup _ _ _ hi hj).eqSymm (.eqRefl _) (.eqRefl _) ?_
  exact distance_radius_mono _ _ H _ _ _ den hD (by ipra_le sl (zero_le D)) b

theorem matrix_distance (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ succ m)
    (lead : Γ ⊢[PRAAx] entry F zero ≐ qone) (shape : Γ ⊢[PRAAx] tableShape A k d)
    (test : Γ ⊢[PRAAx] identityMod F m A k d) (rad : Γ ⊢[PRAAx] bounded z R one)
    (hD : Γ ⊢[PRAAx] le one D)
    (root : Γ ⊢[PRAAx] bounded (evaluate F z) one (succ (residualCost F m A k d R)*D)) :
    Γ ⊢[PRAAx] entryDistances (evaluatedTable A k z) (identityTable k) k one D := by
  unfold entryDistances rowDistances
  ipra_enter [hi,hj] with [hm,len,lead,shape,test,rad,hD,root] using
    [subst_length,subst_entry,GaussianRationalSyntheticDivision.subst_qone,subst_tableShape,
      subst_identityMod,subst_bounded,subst_evaluate,subst_residualCost,subst_evaluatedTable,
      subst_identityTable,subst_cell]
  exact cell_distance hm len lead shape test rad hD root hi hj

#print axioms matrix_distance
#print axioms quotient_cell
#print axioms cell_distance

end LeanProofs.IPRA.Analysis.GaussianIdentityRemainder
