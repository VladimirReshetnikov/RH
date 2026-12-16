import IPRADerivations.Analysis.LinearAlgebra.Gram.SignedDot
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitPositive
import IPRADerivations.Foundations.SignedSums
import IPRADerivations.Core.SumTactics

/-! # Testing a rational Gram kernel on finite signed integer vectors

For each coordinate, split the signed coefficients into two natural
parts. The two mixed forms cost at most the sum of the two diagonal
forms. Summation preserves this comparison for the full dot product. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalNaturalKernel

open_ipra
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiniteGramEnergy (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveGram (dot subst_entry subst_dot dot_succ)

private def summand (K a b : PTm 3) : PTm 2 :=
  let ij := fstT (var 1)
  let yr := sndT (var 1)
  inst3 (cells K (rowB a) (rowB b)) (fstT ij) (sndT ij)
    (pairT (fstT yr) (pairT (var 0) (sndT yr)))

private def block (K a b : PTm 3) : PTm 3 :=
  ap2 (sumF (summand K a b)) (fstT (var 2)) (pairT (pairT (var 0) (var 1)) (sndT (var 2)))


private theorem block_at (K a b : PTm 3) (L i j y r : PTm n) :
    Γ ⊢[PRAAx] inst3 (block K a b) i j (pairT L (pairT y r)) ≐
      ap2 (sumF (summand K a b)) L (pairT (pairT i j) (pairT y r)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,j,pairT L (pairT y r)] (block K a b) ≐ _
  simp only [block,subst_ap2,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ipra_pair_simp using [subst_ap2,subst_pairT]

private theorem block_succ (K a b : PTm 3) (L i j y r : PTm n) :
    Γ ⊢[PRAAx] inst3 (block K a b) i j (pairT (succ L) (pairT y r)) ≐
      inst3 (block K a b) i j (pairT L (pairT y r)) +
        inst3 (cells K (rowB a) (rowB b)) i j (pairT y (pairT L r)) := by
  refine (block_at _ _ _ _ _ _ _ _).eqTrans ((sum_succ' _ _ _).eqTrans ?_)
  refine congrAdd (block_at _ _ _ _ _ _ _ _).eqSymm ?_
  change Γ ⊢[PRAAx] Syn.subst ![L,pairT (pairT i j) (pairT y r)] (summand K a b) ≐ _
  simp only [summand,subst_inst3,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_inst3,subst_pairT]

private theorem row_at (F : PTm 3) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB F) j (pairT i x) ≐ inst3 F i j x := by
  rw [inst2_rowB]
  exact congrInst3 _ (fst_pair _ _) (.eqRefl _) (snd_pair _ _)

private theorem row_zero (K a b : PTm 3) (i N y r : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (block K a b)) i (pairT N (pairT zero (pairT y r))) ≐ zero := by
  refine (oB_at _ _ _ _).eqTrans ?_
  ipra_sum_lin on N [_hj]
  exact (row_at _ _ _ _).eqTrans ((block_at _ _ _ _ _ _ _ _).eqTrans (sum_zero _ _))

private theorem row_succ (K a b : PTm 3) (i N L y r : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (block K a b)) i (pairT N (pairT (succ L) (pairT y r))) ≐
      inst2 (oB (block K a b)) i (pairT N (pairT L (pairT y r))) +
      inst2 (oB (cells K (rowB a) (rowB b))) i (pairT N (pairT y (pairT L r))) := by
  refine (oB_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (congrAdd (oB_at _ _ _ _) (oB_at _ _ _ _)).eqSymm)
  ipra_sum_lin on N [_hj]
  refine (row_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (congrAdd (row_at _ _ _ _) (row_at _ _ _ _)).eqSymm)
  exact block_succ _ _ _ _ _ _ _ _

private def total (K a b : PTm 3) (N L y r : PTm n) :=
  ap2 (sumF (oB (block K a b))) N (pairT N (pairT L (pairT y r)))

private theorem total_zero (K a b : PTm 3) (N y r : PTm n) :
    Γ ⊢[PRAAx] total K a b N zero y r ≐ zero := by
  unfold total
  refine Prf.eqTrans ?_ (sum_zeroB N zero)
  apply sum_congr_bounded
  ipra_enter [_hi]
  simp only [inst2,PTm.subst_zero]
  exact row_zero _ _ _ _ _ _ _

private theorem total_succ (K a b : PTm 3) (N L y r : PTm n) :
    Γ ⊢[PRAAx] total K a b N (succ L) y r ≐ total K a b N L y r +
      form K (rowB a) (rowB b) N y (pairT L r) := by
  unfold total form
  refine Prf.eqTrans ?_ (sum_mix _ _ _ _ _)
  apply sum_congr_bounded
  ipra_enter [_hi]
  exact (row_succ _ _ _ _ _ _ _ _).eqTrans (mix_at _ _ _ _ _).eqSymm

private def comparison (K : PTm 3) (A : ZB3) (N L y r : PTm n) :=
  le (total K A.pos A.neg N L y r + total K A.neg A.pos N L y r)
    (total K A.pos A.pos N L y r + total K A.neg A.neg N L y r)

ipra_subst total
ipra_subst comparison

private theorem advance (A : ZB3) (r : PTm n) {K : PTm 3} {F : PTm 2}
    {G m D N x y L : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] gram K F G m D N x y)
    (ih : Γ ⊢[PRAAx] comparison K A N L y r) :
    Γ ⊢[PRAAx] comparison K A N (succ L) y r := by
  unfold comparison at ih ⊢
  have inc := positive (rowB A.pos) (rowB A.neg) (pairT L r) gs gp h
  have e (a b : PTm 3) := total_succ (Γ := Γ) K a b N L y r
  refine le_congr (congrAdd (e A.pos A.neg) (e A.neg A.pos)).eqSymm
    (congrAdd (e A.pos A.pos) (e A.neg A.neg)).eqSymm ?_
  ipra_le sl ih + sl inc

private theorem compare_all (A : ZB3) (L r : PTm n) {K : PTm 3} {F : PTm 2}
    {G m D N x y : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] gram K F G m D N x y) :
    Γ ⊢[PRAAx] comparison K A N L y r := by
  ipra_induct L using [subst_comparison]
  · have e (a b : PTm 3) := total_zero (Γ := Γ) K a b N y r
    exact le_congr (congrAdd (e A.pos A.neg) (e A.neg A.pos)).eqSymm
      (congrAdd (e A.pos A.pos) (e A.neg A.neg)).eqSymm (le_refl _)
  · ipra_step [ih] with [gs,gp,h] using [subst_symmetric,subst_positivePivots,subst_gram,subst_comparison]
    exact advance A _ gs gp h ih

private def part (K a b : PTm 3) (L i j y r : PTm n) :=
  inst3 (block K a b) i j (pairT L (pairT y r))

private def expansion (K : PTm 3) (A : ZB3) (L i j y r : PTm n) : ZT n :=
  ⟨part K A.pos A.pos L i j y r + part K A.neg A.neg L i j y r,
    part K A.pos A.neg L i j y r + part K A.neg A.pos L i j y r⟩

private theorem part_succ (K a b : PTm 3) (L i j y r : PTm n) :
    Γ ⊢[PRAAx] part K a b (succ L) i j y r ≐ part K a b L i j y r +
      inst3 a L i r * (inst3 b L j r * inst3 K i j y) := by
  refine (block_succ _ _ _ _ _ _ _ _).eqTrans (congrAdd (.eqRefl _) ?_)
  exact (cells_at _ _ _ _ _ _ _).eqTrans (congrMul (row_at _ _ _ _)
    (congrMul (row_at _ _ _ _) (.eqRefl _)))

private theorem subst_expansion {m : ℕ} (σ : Fin n → PTm m) (K : PTm 3) (A : ZB3)
    (L i j y r : PTm n) :
    (expansion K A L i j y r).subst σ = expansion K A (Syn.subst σ L) (Syn.subst σ i)
      (Syn.subst σ j) (Syn.subst σ y) (Syn.subst σ r) := by
  simp [expansion,part,ZT.subst]

private theorem expand_step (K : PTm 3) (A : ZB3) (L i j y r : PTm n)
    (ih : Γ ⊢[PRAAx] ZT.eq (expansion K A L i j y r)
      (ZT.ofNat (inst3 K i j y) * dot A A L i j r r)) :
    Γ ⊢[PRAAx] ZT.eq (expansion K A (succ L) i j y r)
      (ZT.ofNat (inst3 K i j y) * dot A A (succ L) i j r r) := by
  apply ZT.derive
  rw [ZT.toZ_mul,dot_succ,_root_.mul_add,← ZT.toZ_mul,← ZT.toZ_eq ih,ZT.toZ_ofNat]
  have e (a b : PTm 3) := natEq (part_succ (Γ := Γ) K a b L i j y r)
  simp only [expansion,entry,ZT.toZ,Q.mk_add,map_add,e,Q.mk_mul,map_mul]
  ring

private theorem expand (K : PTm 3) (A : ZB3) (L i j y r : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (expansion K A L i j y r)
      (ZT.ofNat (inst3 K i j y) * dot A A L i j r r) := by
  ipra_induct L using [ZT.subst_eq,subst_expansion,ZT.subst_mul,ZT.subst_ofNat,subst_inst3,subst_dot]
  · apply ZT.derive
    have e (a b : PTm 3) := natEq ((block_at (Γ := Γ) K a b zero i j y r).eqTrans (sum_zero _ _))
    rw [ZT.toZ_mul,show ZT.toZ Γ (dot A A zero i j r r) = 0 from ZB.toZ_sum_zero _ _]
    simp only [expansion,part,ZT.toZ,Q.mk_add,map_add,e,Q.mk_zero,map_zero]
    ring
  · ipra_step [ih] using [ZT.subst_eq,subst_expansion,ZT.subst_mul,ZT.subst_ofNat,subst_inst3,subst_dot]
    simp only [InductTactics.ztShift,ZT.subst_ofNat,subst_inst3] at ih ⊢
    exact expand_step K A _ _ _ _ _ ih

def testEntry (A B : ZB3) (K : PTm 3) (L y r z i j : PTm n) :=
  ZT.eq (entry B i j z) (ZT.ofNat (inst3 K i j y) * dot A A L i j r r)

def testRow (A B : ZB3) (K : PTm 3) (N L y r z i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ testEntry A B K (Syn.shift L) (Syn.shift y)
    (Syn.shift r) (Syn.shift z) (Syn.shift i) (var 0))

def tests (A B : ZB3) (K : PTm 3) (N L y r z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ testRow A B K (Syn.shift N) (Syn.shift L)
    (Syn.shift y) (Syn.shift r) (Syn.shift z) (var 0))

ipra_subst testEntry [ZT.subst_eq,subst_entry,ZT.subst_ofNat,ZT.subst_mul,subst_dot]
ipra_subst testRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst tests [Syn.subst_shift,Syn.shift_subst]

private theorem row_equality (A B : ZB3) (K : PTm 3) (N L y r z i : PTm n)
    (h : Γ ⊢[PRAAx] testRow A B K N L y r z i) :
    let v := pairT N (pairT L (pairT y r))
    Γ ⊢[PRAAx] inst2 (oB B.pos) i (pairT N z) +
      (inst2 (oB (block K A.pos A.neg)) i v + inst2 (oB (block K A.neg A.pos)) i v) ≐
      (inst2 (oB (block K A.pos A.pos)) i v + inst2 (oB (block K A.neg A.neg)) i v) +
        inst2 (oB B.neg) i (pairT N z) := by
  dsimp only
  refine (congrAdd (oB_at _ _ _ _) (congrAdd (oB_at _ _ _ _) (oB_at _ _ _ _))).eqTrans ?_
  refine Prf.eqTrans ?_ (congrAdd (congrAdd (oB_at _ _ _ _) (oB_at _ _ _ _)) (oB_at _ _ _ _)).eqSymm
  ipra_sum_lin on N [hj]
  refine (congrAdd (row_at _ _ _ _) (congrAdd (row_at _ _ _ _) (row_at _ _ _ _))).eqTrans ?_
  refine Prf.eqTrans ?_ (congrAdd (congrAdd (row_at _ _ _ _) (row_at _ _ _ _)) (row_at _ _ _ _)).eqSymm
  ipra_scope j sh Δ shifting [L,i,y,r,z]
  have e := h.allOpen.wk.impE hj
  exact ZT.derive (u := entry B i' j z') (v := expansion K A L' i' j y' r')
    ((ZT.toZ_eq e).trans (ZT.toZ_eq (expand _ _ _ _ _ _ _)).symm)

private theorem equality (A B : ZB3) (K : PTm 3) (M N L y r z : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶ testRow A B K (Syn.shift N)
      (Syn.shift L) (Syn.shift y) (Syn.shift r) (Syn.shift z) (var 0))) :
    let v := pairT N (pairT L (pairT y r))
    Γ ⊢[PRAAx] ap2 (sumF (oB B.pos)) M (pairT N z) +
      (ap2 (sumF (oB (block K A.pos A.neg))) M v + ap2 (sumF (oB (block K A.neg A.pos))) M v) ≐
      (ap2 (sumF (oB (block K A.pos A.pos))) M v + ap2 (sumF (oB (block K A.neg A.neg))) M v) +
        ap2 (sumF (oB B.neg)) M (pairT N z) := by
  dsimp only
  ipra_sum_lin on M [hi]
  exact row_equality _ _ _ _ _ _ _ _ _ (h.allOpen.wk.impE hi)

theorem tests_nonnegative {A B : ZB3} {K : PTm 3} {F : PTm 2} {G m D N x y L r z : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] gram K F G m D N x y)
    (t : Γ ⊢[PRAAx] tests A B K N L y r z) :
    Γ ⊢[PRAAx] le (ap2 (sumF (oB B.neg)) N (pairT N z))
      (ap2 (sumF (oB B.pos)) N (pairT N z)) := by
  have e := equality A B K N N L y r z t
  have bound := compare_all A L r gs gp h
  unfold comparison total at bound
  have u := le_congr (.eqRefl _) e.eqSymm (le_refl _)
  ipra_le sl bound + sl u

#print axioms tests_nonnegative

end LeanProofs.IPRA.Analysis.RationalNaturalKernel
