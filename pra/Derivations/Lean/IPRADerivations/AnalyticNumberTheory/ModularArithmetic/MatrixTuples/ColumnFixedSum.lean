import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnClassWeight
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnIntertwinerTest

/-! # Reduction to a fixed set of initial columns

For a class weight, the incidence sum is independent of the chosen
basis. It equals the sum over all group elements whose first d j
columns are those of the source S. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular hiding initial subst_initial
open SpreadSplit (reverseConjugate)
open LeanProofs.IPRA.Foundations.SignedIncidence (weighted weighted_at)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (signed_sum)
open LeanProofs.IPRA.Combinatorics.FrameMoments (columnWeights)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d j r S a b x : PTm n} {f : ZB}

def fixedData (p N i S : PTm n) := pairT (pairT p N) (pairT i S)

def fixedBody : PTm 2 :=
  let p := fstT (fstT (var 1))
  let N := sndT (fstT (var 1))
  let i := fstT (sndT (var 1))
  let S := sndT (sndT (var 1))
  eqb (initial p N (groupWord p N one (var 0)) i) (initial p N S i)

def fixedSum (f : ZB) (p N i S x : PTm n) :=
  (weighted f fixedBody).sum (survivors p N one) (pairT x (fixedData p N i S))

ipra_subst fixedData
ipra_subst fixedSum [ZB.subst_sum,subst_survivors,subst_fixedData]

theorem fixed_at (p N i S a : PTm n) :
    Γ ⊢[PRAAx] inst2 fixedBody a (fixedData p N i S) ≐
      eqb (initial p N (groupWord p N one a) i) (initial p N S i) := by
  unfold fixedData
  ipra_eval [fixedBody,subst_initial,subst_groupWord]

theorem fixed_test (y : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] le (d*j) N) (hb : Γ ⊢[PRAAx] lt b (survivors p N one))
    (hs : Γ ⊢[PRAAx] stable p N S (d*j)) (ha : Γ ⊢[PRAAx] lt a (survivors p N one)) :
    Γ ⊢[PRAAx] inst2 (colB (incident test)) a (pairT b (testInput p N d j S y)) ≐
      inst2 fixedBody (inst2 reverseConjugate a (conjugationInput p N (basis p N b)))
        (fixedData p N (d*j) S) :=
  (test_at_basis y hf hi hb hs ha).eqTrans ((Common.congrEqb
    (initial_congr _ _ _ (reindex_word hf (basis_belongs hf hb) ha).eqSymm) (.eqRefl _)).eqTrans
      (fixed_at _ _ _ _ _).eqSymm)

theorem fixed_column (y : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] le (d*j) N) (hb : Γ ⊢[PRAAx] lt b (survivors p N one))
    (hs : Γ ⊢[PRAAx] stable p N S (d*j)) (h : Γ ⊢[PRAAx] classWeight f p N x) :
    Γ ⊢[PRAAx] ZT.eq (Foundations.SignedIncidence.column f (incident test)
      (survivors p N one) b x (testInput p N d j S y)) (fixedSum f p N (d*j) S x) := by
  unfold Foundations.SignedIncidence.column fixedSum
  refine signed_sum (conjugation_embeds hf (basis_belongs hf hb)) ?_
  ipra_enter [ha] with [hf,hi,hb,hs,h] using [subst_field,subst_stable,subst_classWeight,
    subst_survivors,subst_testInput,subst_fixedData,subst_basis,subst_conjugationInput]
  apply ZT.derive
  rw [weighted_at,weighted_at,ZT.toZ_eq (reindex_weight hf (basis_belongs hf hb) ha h),
    ZT.toZ_ofNat,ZT.toZ_ofNat,natEq (fixed_test _ hf hi hb hs ha)]

#print axioms fixed_column

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
