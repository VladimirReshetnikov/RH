import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleMassList

/-! # Masked scalar sums give the point values of a residue list

Each record can have a different modulus, mask and coefficient.
The same realization works at every requested residue X. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open PrimaryFamily (weightedPoint subst_weightedPoint pointTerms_at pointSum)
open Primes (prime)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteSum (sum subst_sum termwiseEq subst_term sum_ext)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F c H : PTm 2} {p m N x i : PTm n}

def massPointTerms (F c H : PTm 2) : PTm 2 :=
  let l := fstT (var 1)
  let r := sndT (var 1)
  massPoint F c (fstT l) (sndT l) (fstT r) (inst2 H (var 0) (sndT r))

def massPointSum (F c H : PTm 2) (p m X N x : PTm n) :=
  sum (massPointTerms F c H) N (pairT (pairT p m) (pairT X x))

ipra_subst massPointSum [subst_sum,subst_pairT]

theorem massPointTerms_at (F c H : PTm 2) (p m X x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (massPointTerms F c H) i (pairT (pairT p m) (pairT X x)) ≐
      massPoint F c p m X (inst2 H i x) := by
  ipra_eval! [massPointTerms,subst_massPoint,subst_inst2]

theorem massList_point (X : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] massList F c H p m N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] weightedPoint F residueProgram p m X (inst2 (massEntries c H) i (massArgs p m x)) ≐
      massPoint F c p m X (inst2 H i x) := by
  ipra_rw [massEntries_at] using [subst_weightedPoint]
  exact massLift_point X hp hm (massList_at h hi)

theorem massList_sum (X : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] massList F c H p m N x) :
    Γ ⊢[PRAAx] pointSum F residueProgram (massEntries c H) p m X N (massArgs p m x) ≐
      massPointSum F c H p m X N x := by
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hi] with [hp,hm,h] using [Fermat.subst_prime,subst_massList,subst_term,subst_rationalEq,
    subst_pairT,subst_massArgs]
  apply rationalEq_of_eq
  exact ipra_chain [pointTerms_at F residueProgram (massEntries c H) _ _ _ _ _,
    massList_point _ hp hm h hi,← massPointTerms_at F c H _ _ _ _ _]

#print axioms massPointTerms_at
#print axioms massList_point
#print axioms massList_sum

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
