import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedPairing

/-! # Two finite families with independent parameters and reciprocal budgets -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.Analysis.RationalSignedPairing

open_ipra
open RationalFiniteSum (term sum termwiseEq sum_ext subst_term subst_sum)
open RationalArgmin (rationalEq rationalLE subst_rationalEq rationalLE_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open RationalDivision (rationalEq_of_eq)
open GaussianRationalSyntheticBounds (natCode)
open RationalEnergyComparison (paired_squares)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def squares (a : PTm 2) (N x : PTm n) := sum (multiply a a) N x

ipra_subst squares [subst_sum]

def dotBody (a b : PTm 2) : PTm 2 :=
  multiply (inst2 a (var 0) (fstT (var 1))) (inst2 b (var 0) (sndT (var 1)))

def dot (a b : PTm 2) (N x y : PTm n) := sum (dotBody a b) N (pairT x y)

ipra_subst dot [subst_sum,subst_pairT]

theorem dot_at (a b : PTm 2) (x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (dotBody a b) i (pairT x y) ≐ multiply (inst2 a i x) (inst2 b i y) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x y] (dotBody a b) ≐ _
  simp only [dotBody,subst_multiply,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair x y,snd_pair x y] using [subst_multiply,subst_inst2]

theorem dot_self (a : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] dot a a N x x ≐ squares a N x := by
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hi] using [subst_rationalEq,subst_term,subst_pairT]
  apply rationalEq_of_eq
  refine (dot_at a a _ _ _).eqTrans ?_
  unfold term inst2
  rw [subst_multiply]
  exact .eqRefl _

theorem dot_bound (a b : PTm 2) {N x y k d s : PTm n}
    (hk : Γ ⊢[PRAAx] le one k)
    (small : Γ ⊢[PRAAx] rationalLE (multiply (natCode (k*(d*d))) (squares a N x)) (natCode one))
    (large : Γ ⊢[PRAAx] rationalLE (squares b N y) (natCode (k*(s*s)))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (dot a b N x y)) (natCode s) := by
  let A : PTm 2 := inst2 a (var 0) (fstT (var 1))
  let B : PTm 2 := inst2 b (var 0) (sndT (var 1))
  have left : Γ ⊢[PRAAx] sum (multiply A A) N (pairT x y) ≐ squares a N x := by
    apply sum_ext
    unfold termwiseEq
    ipra_enter [hi] using [subst_rationalEq,subst_term,subst_pairT]
    apply rationalEq_of_eq
    unfold term inst2
    simp only [A,subst_multiply,subst_inst2,subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_rw [fst_pair _ _] using [subst_multiply,subst_inst2]
  have right : Γ ⊢[PRAAx] sum (multiply B B) N (pairT x y) ≐ squares b N y := by
    apply sum_ext
    unfold termwiseEq
    ipra_enter [hi] using [subst_rationalEq,subst_term,subst_pairT]
    apply rationalEq_of_eq
    unfold term inst2
    simp only [B,subst_multiply,subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_rw [snd_pair _ _] using [subst_multiply,subst_inst2]
  have cs := cauchy (Γ := Γ) A B N (pairT x y)
  exact paired_squares hk cs.andE₁ cs.andE₂.andE₁ cs.andE₂.andE₂
    (rationalLE_congr (multiply_congr (.eqRefl _) left.eqSymm) (.eqRefl _) small)
    (rationalLE_congr right.eqSymm (.eqRefl _) large)

#print axioms dot_bound

end LeanProofs.IPRA.Analysis.RationalSignedPairing
