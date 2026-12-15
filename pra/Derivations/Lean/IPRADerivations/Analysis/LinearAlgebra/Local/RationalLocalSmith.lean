import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPivotElimination
import IPRADerivations.Foundations.BoundedSyntaxInduction
import IPRADerivations.Foundations.SignedSums

/-!
# Full `p`-local Smith Normal Form in iPRA

This module iterates `smithOneStep` up to `minNat M N` using primitive recursion
(`rec2`), proves the invariant by bounded-formula induction
(`BoundedSyntaxInduction.induction`), and establishes the general rectangular and
square `p`-local Smith Normal Form theorems along with diagonal determinant and
prime-valuation identities:

- `minNat`, `smithState`, `smithFinal`, `smithS`, `smithL`, `smithLinv`,
  `smithR`, `smithRinv`
- `smithState_inv`, `local_smith_normal_form`, `local_smith_unimodular_left`,
  `local_smith_unimodular_right`, `local_smith_integral`,
  `local_smith_factorization`, `local_smith_off_diag_zero`,
  `local_smith_div_chain`, `local_smith_diag_div`
- `isDiagMat`, `diagProd`, `diagValSum`
- `determinant_diag_eq_prod`, `diagProd_nonzero_iff`, `diagProd_val`,
  `determinant_diag_val`
- `local_smith_square_det_eq`, `local_smith_square_nonzero_iff`,
  `local_smith_square_det_val`
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.RationalLocalSmith

open_ipra
open LeanProofs.IPRA (ZB)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq rationalEq_congr)
open RationalArithmetic (add multiply subst_add subst_multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans
  rationalEq_recode rationalEq_multiply_congr multiply_zero_left multiply_zero_right
  multiply_one_right)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalMatrixAlgebra (isLt condVal isLt_of_lt isLt_of_le isLt_congr condVal_one condVal_zero
  condVal_congr subst_isLt subst_condVal subst_succ_eq_shift cell_congr
  matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans subst_matEq
  matMul subst_matMul integralRect integralRect_intro integralRect_at subst_integralRect
  identityMat subst_identityMat unimodular subst_unimodular unimodular_det_unit
  determinant_congr determinant_congr_matEq determinant_matMul)
open RationalBlockMatrices (extendDiag1 subst_extendDiag1 extendDiag1_zero_zero
  determinant_extendDiag1 blockDiagMat subst_blockDiagMat
  blockDiagMat_tl blockDiagMat_tr blockDiagMat_bl blockDiagMat_br determinant_blockDiag)
open RationalPrimeSumFloor (atLeast subst_atLeast)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value congr_value value_multiply)
open RationalPrimeValuationOrder (not_nonzero_of_rationalEq_zero nonzero_of_rationalEq value_one)
open RationalScalarDeterminantGaussianEmbedding (product determinant subst_product subst_determinant
  product_zero product_succ empty_determinant)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalPivotElimination (packState stS stL stLinv stR stRinv
  subst_packState subst_stS subst_stL subst_stLinv subst_stR subst_stRinv
  stS_pack stL_pack stLinv_pack stR_pack stRinv_pack
  smithOneStep smithOneStep_congr subst_smithOneStep
  smithPrefixZero smithPrefixZero_at subst_smithPrefixZero
  smithDivChain smithDivChain_at subst_smithDivChain
  smithInvCore smithInv subst_smithInvCore subst_smithInv
  smithInv_zero smithOneStep_preserves)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem fin_succ_zero {k : ℕ} : Fin.succ (0 : Fin (k + 1)) = (1 : Fin (k + 1 + 1)) := rfl
private theorem fin_succ_one {k : ℕ} : Fin.succ (1 : Fin (k + 1 + 1)) = (2 : Fin (k + 1 + 1 + 1)) := rfl
@[simp] private theorem up_inst_zero (a : PTm n) : Syn.up (Syn.inst a) (0 : Fin (n + 1 + 1)) = var 0 := rfl
@[simp] private theorem up_inst_one (a : PTm n) : Syn.up (Syn.inst a) (1 : Fin (n + 1 + 1)) = Syn.shift a := rfl

private theorem subst_one {l : ℕ} (σ : Fin n → PTm l) : Syn.subst σ (one : PTm n) = one := by
  simp only [one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-! ## Section 1: Minimum of two natural-number terms -/

/-- Minimum of two natural-number terms `minNat M N`. -/
def minNat (M N : PTm n) : PTm n := condVal (isLt M N) M N

ipra_subst minNat [subst_condVal, subst_isLt]

theorem minNat_congr {M M' N N' : PTm n} (hM : Γ ⊢[PRAAx] M ≐ M')
    (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] minNat M N ≐ minNat M' N' := by
  ipra_congr (minNat (var 0) (var 1) : PTm 2) with [hM, hN]

theorem minNat_le_left (M N : PTm n) : Γ ⊢[PRAAx] le (minNat M N) M := by
  refine .orE (lt_or_le M N) ?_ ?_
  · exact le_congr (condVal_one (isLt_of_lt Prf.hyp0)).eqSymm (.eqRefl M) (le_refl M)
  · exact le_congr (condVal_zero (isLt_of_le Prf.hyp0)).eqSymm (.eqRefl M) Prf.hyp0

theorem minNat_le_right (M N : PTm n) : Γ ⊢[PRAAx] le (minNat M N) N := by
  refine .orE (lt_or_le M N) ?_ ?_
  · exact le_congr (condVal_one (isLt_of_lt Prf.hyp0)).eqSymm (.eqRefl N) (le_of_lt Prf.hyp0)
  · exact le_congr (condVal_zero (isLt_of_le Prf.hyp0)).eqSymm (.eqRefl N) (le_refl N)

theorem minNat_eq_or (M N : PTm n) :
    Γ ⊢[PRAAx] (minNat M N ≐ M) ⋎ (minNat M N ≐ N) :=
  .orE (lt_or_le M N) (.orI₁ (condVal_one (isLt_of_lt Prf.hyp0)))
    (.orI₂ (condVal_zero (isLt_of_le Prf.hyp0)))

theorem minNat_self (m : PTm n) : Γ ⊢[PRAAx] minNat m m ≐ m :=
  condVal_zero (isLt_of_le (le_refl m))

/-! ## Section 2: Iterative `p`-local Smith state via `rec2` -/

/-- Packed static parameter tuple `(p, A, M, N)` for `rec2`. -/
def smithParams (p A M N : PTm n) : PTm n := pairT p (pairT A (pairT M N))

ipra_subst smithParams [subst_pairT]

private theorem smithParams_p (p A M N : PTm n) :
    Γ ⊢[PRAAx] fstT (smithParams p A M N) ≐ p :=
  fst_pair _ _

private theorem smithParams_A (p A M N : PTm n) :
    Γ ⊢[PRAAx] fstT (sndT (smithParams p A M N)) ≐ A :=
  (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)

private theorem smithParams_M (p A M N : PTm n) :
    Γ ⊢[PRAAx] fstT (sndT (sndT (smithParams p A M N))) ≐ M :=
  (congrFst ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (fst_pair _ _)

private theorem smithParams_N (p A M N : PTm n) :
    Γ ⊢[PRAAx] sndT (sndT (sndT (smithParams p A M N))) ≐ N :=
  (congrSnd ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ _)

private def smithInitBase : PTm 1 :=
  let A := fstT (sndT (var 0))
  let M := fstT (sndT (sndT (var 0)))
  let N := sndT (sndT (sndT (var 0)))
  packState A (identityMat M) (identityMat M) (identityMat N) (identityMat N)

private def smithRecStep : PTm 3 :=
  let p := fstT (var 2)
  let M := fstT (sndT (sndT (var 2)))
  let N := sndT (sndT (sndT (var 2)))
  smithOneStep p M N (var 0) (var 1)

/-- Primitive recursive 2-argument function iterating `smithOneStep`. -/
def smithStateF : PR 2 := rec2 smithInitBase smithRecStep

/-- Packed 5-tuple `(S, L, Linv, R, Rinv)` after `k` steps of `p`-local Smith reduction. -/
def smithState (p A M N k : PTm n) : PTm n := ap2 smithStateF k (smithParams p A M N)

ipra_subst smithState [subst_ap2, subst_smithParams]

theorem smithState_congr {p p' A A' M M' N N' k k' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hA : Γ ⊢[PRAAx] A ≐ A')
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] smithState p A M N k ≐ smithState p' A' M' N' k' := by
  ipra_congr (smithState (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hp, hA, hM, hN, hk]

theorem smithState_zero (p A M N : PTm n) :
    Γ ⊢[PRAAx] smithState p A M N zero ≐
      packState A (identityMat M) (identityMat M) (identityMat N) (identityMat N) := by
  have hrec : Γ ⊢[PRAAx] smithState p A M N zero ≐
      Syn.subst ![smithParams p A M N] smithInitBase :=
    rec2_zero (Γ := Γ) smithInitBase smithRecStep (smithParams p A M N)
  have hsub : Syn.subst ![smithParams p A M N] smithInitBase =
      packState (fstT (sndT (smithParams p A M N)))
        (identityMat (fstT (sndT (sndT (smithParams p A M N)))))
        (identityMat (fstT (sndT (sndT (smithParams p A M N)))))
        (identityMat (sndT (sndT (sndT (smithParams p A M N)))))
        (identityMat (sndT (sndT (sndT (smithParams p A M N))))) := by
    simp only [smithInitBase, subst_packState, subst_identityMat, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero]
  have hpack : Γ ⊢[PRAAx]
      packState (fstT (sndT (smithParams p A M N)))
        (identityMat (fstT (sndT (sndT (smithParams p A M N)))))
        (identityMat (fstT (sndT (sndT (smithParams p A M N)))))
        (identityMat (sndT (sndT (sndT (smithParams p A M N)))))
        (identityMat (sndT (sndT (sndT (smithParams p A M N))))) ≐
      packState A (identityMat M) (identityMat M) (identityMat N) (identityMat N) := by
    ipra_congr (packState (var 0) (identityMat (var 1)) (identityMat (var 1))
        (identityMat (var 2)) (identityMat (var 2)) : PTm 3)
      with [smithParams_A p A M N, smithParams_M p A M N, smithParams_N p A M N]
      using [subst_packState, subst_identityMat]
  exact hrec.eqTrans ((Eq.mp (congrArg (fun t => Γ ⊢[PRAAx] Syn.subst ![smithParams p A M N] smithInitBase ≐ t) hsub)
    (.eqRefl _)).eqTrans hpack)

theorem smithState_succ (p A M N k : PTm n) :
    Γ ⊢[PRAAx] smithState p A M N (succ k) ≐
      smithOneStep p M N k (smithState p A M N k) := by
  have hrec : Γ ⊢[PRAAx] smithState p A M N (succ k) ≐
      Syn.subst ![k, smithState p A M N k, smithParams p A M N] smithRecStep :=
    rec2_succ (Γ := Γ) smithInitBase smithRecStep k (smithParams p A M N)
  have hsub : Syn.subst ![k, smithState p A M N k, smithParams p A M N] smithRecStep =
      smithOneStep (fstT (smithParams p A M N))
        (fstT (sndT (sndT (smithParams p A M N))))
        (sndT (sndT (sndT (smithParams p A M N))))
        k (smithState p A M N k) := by
    simp only [smithRecStep, subst_smithOneStep, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  have hcon : Γ ⊢[PRAAx]
      Syn.subst ![k, smithState p A M N k, smithParams p A M N] smithRecStep ≐
      smithOneStep p M N k (smithState p A M N k) := by
    rw [hsub]
    exact smithOneStep_congr (smithParams_p p A M N) (smithParams_M p A M N)
      (smithParams_N p A M N) (.eqRefl k) (.eqRefl (smithState p A M N k))
  exact hrec.eqTrans hcon

/-- Final packed Smith Normal Form state after `minNat M N` steps. -/
def smithFinal (p A M N : PTm n) : PTm n := smithState p A M N (minNat M N)

def smithS (p A M N : PTm n) : PTm n := stS (smithFinal p A M N)
def smithL (p A M N : PTm n) : PTm n := stL (smithFinal p A M N)
def smithLinv (p A M N : PTm n) : PTm n := stLinv (smithFinal p A M N)
def smithR (p A M N : PTm n) : PTm n := stR (smithFinal p A M N)
def smithRinv (p A M N : PTm n) : PTm n := stRinv (smithFinal p A M N)

ipra_subst smithFinal
ipra_subst smithS
ipra_subst smithL
ipra_subst smithLinv
ipra_subst smithR
ipra_subst smithRinv

/-! ## Section 3: Bounded-formula induction and rectangular Smith theorems -/

/-- Bounded step invariant formula at step `k`. -/
def smithStepInvFm (p A M N k : PTm n) : Fm PTm n :=
  le k (minNat M N) ⟶ smithInv p A M N (smithState p A M N k) k

ipra_subst smithStepInvFm

private def rationalEqB {m : ℕ} (a b : PTm m) : BFm m :=
  .eq (RationalArgmin.left a b) (RationalArgmin.left b a)

private def integralB {m : ℕ} (p x : PTm m) : BFm m :=
  .not (.eq (rem (denominatorOf x) p) zero)

private def nonzeroB {m : ℕ} (x : PTm m) : BFm m :=
  BFm.le one (zabs (numeratorOf x))

private def zleB {m : ℕ} (u v : ZT m) : BFm m :=
  BFm.le (u.pos + v.neg) (v.pos + u.neg)

private def atLeastB {m : ℕ} (p : PTm m) (k : ZT m) (x : PTm m) : BFm m :=
  .imp (nonzeroB x) (zleB k (value p x))

private def matEqRowB {m : ℕ} (A B N i : PTm m) : BFm m :=
  .all N (rationalEqB (cell (Syn.shift A) (Syn.shift i) (var 0))
    (cell (Syn.shift B) (Syn.shift i) (var 0)))

private def matEqB {m : ℕ} (A B M N : PTm m) : BFm m :=
  .all M (matEqRowB (Syn.shift A) (Syn.shift B) (Syn.shift N) (var 0))

private def integralRectRowB {m : ℕ} (p A N i : PTm m) : BFm m :=
  .all N (integralB (Syn.shift p) (cell (Syn.shift A) (Syn.shift i) (var 0)))

private def integralRectB {m : ℕ} (p A M N : PTm m) : BFm m :=
  .all M (integralRectRowB (Syn.shift p) (Syn.shift A) (Syn.shift N) (var 0))

private def unimodularB {m : ℕ} (p A B k : PTm m) : BFm m :=
  .and (integralRectB p A k k)
    (.and (integralRectB p B k k)
      (.and (matEqB (matMul A B k k k) (identityMat k) k k)
        (matEqB (matMul B A k k k) (identityMat k) k k)))

private def smithPrefixZeroB {m : ℕ} (M N S k : PTm m) : BFm m :=
  .all M (.all (Syn.shift N)
    (.imp (.or (BFm.lt (var 1) (Syn.shift (Syn.shift k))) (BFm.lt (var 0) (Syn.shift (Syn.shift k))))
      (.imp (.not (.eq (var 1) (var 0)))
        (rationalEqB (cell (Syn.shift (Syn.shift S)) (var 1) (var 0)) scalarZero))))

private def smithDivChainB {m : ℕ} (p M N S k : PTm m) : BFm m :=
  let s2 := fun (t : PTm m) => Syn.shift (Syn.shift t)
  let s3 := fun (t : PTm m) => Syn.shift (s2 t)
  .all k (.all (Syn.shift M) (.all (s2 N)
    (.imp (BFm.le (var 2) (var 1))
      (.imp (BFm.le (var 2) (var 0))
        (.and (atLeastB (s3 p) (value (s3 p) (cell (s3 S) (var 2) (var 2))) (cell (s3 S) (var 1) (var 0)))
          (.imp (rationalEqB (cell (s3 S) (var 2) (var 2)) scalarZero)
            (rationalEqB (cell (s3 S) (var 1) (var 0)) scalarZero)))))))

private def smithInvCoreB {m : ℕ} (p A M N S L Linv R Rinv k : PTm m) : BFm m :=
  .and (unimodularB p L Linv M)
    (.and (unimodularB p R Rinv N)
      (.and (integralRectB p S M N)
        (.and (matEqB S (matMul (matMul L A M M N) R M N N) M N)
          (.and (smithPrefixZeroB M N S k)
            (smithDivChainB p M N S k)))))

private def smithInvB {m : ℕ} (p A M N st k : PTm m) : BFm m :=
  smithInvCoreB p A M N (stS st) (stL st) (stLinv st) (stR st) (stRinv st) k

private def smithStepInvB {m : ℕ} (p A M N k : PTm m) : BFm m :=
  .imp (BFm.le k (minNat M N)) (smithInvB p A M N (smithState p A M N k) k)

private theorem formula_smithStepInvB {m : ℕ} (p A M N k : PTm m) :
    formula (smithStepInvB p A M N k) = smithStepInvFm p A M N k := rfl

private theorem smithInv_congr_st {p A M N st st' k : PTm n}
    (hst : Γ ⊢[PRAAx] st ≐ st') (h : Γ ⊢[PRAAx] smithInv p A M N st k) :
    Γ ⊢[PRAAx] smithInv p A M N st' k := by
  ipra_eqSubsts (smithInv (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Fm PTm 6)
    with [.eqRefl p, .eqRefl A, .eqRefl M, .eqRefl N, hst, .eqRefl k] from h

/-- Bounded induction theorem: for every `k ≤ minNat M N`, `smithState p A M N k` satisfies
the Smith Normal Form invariant `smithInv p A M N (smithState p A M N k) k`. -/
theorem smithState_inv (p A M N k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A M N)
    (hk : Γ ⊢[PRAAx] le k (minNat M N)) :
    Γ ⊢[PRAAx] smithInv p A M N (smithState p A M N k) k := by
  let p₁ := Syn.shift p
  let A₁ := Syn.shift A
  let M₁ := Syn.shift M
  let N₁ := Syn.shift N
  let B := smithStepInvB p₁ A₁ M₁ N₁ (var 0)
  have hall : Γ ⊢[PRAAx] .all (formula B) := by
    refine induction_of_formula B (formula_smithStepInvB p₁ A₁ M₁ N₁ (var 0)) ?_ ?_
    · simp only [p₁, A₁, M₁, N₁, subst_smithStepInvFm, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift]
      refine .impI ?_
      have h0 : (le zero (minNat M N) :: Γ) ⊢[PRAAx]
          smithInv p A M N
            (packState A (identityMat M) (identityMat M) (identityMat N) (identityMat N)) zero :=
        smithInv_zero p A M N hp.wk hA.wk
      exact smithInv_congr_st (smithState_zero p A M N).eqSymm h0
    · have hrepl : ∀ t : PTm n, Syn.subst (Syn.repl (succ (var 0))) (Syn.shift t) = Syn.shift t := by
        intro t
        calc
          Syn.subst (Syn.repl (succ (var 0))) (Syn.shift t) =
              Syn.subst (fun i => Syn.repl (succ (var 0)) i.succ) t := Syn.subst_shift _ t
          _ = Syn.shift t := by simp [Syn.repl, Syn.shift]
      have hstep : (smithStepInvFm p₁ A₁ M₁ N₁ (var 0) :: Γ.map Fm.shift) ⊢[PRAAx]
          smithStepInvFm p₁ A₁ M₁ N₁ (succ (var 0)) := by
        refine .impI ?_
        let Δ := le (succ (var 0)) (minNat M₁ N₁) :: smithStepInvFm p₁ A₁ M₁ N₁ (var 0) :: Γ.map Fm.shift
        have hltMin : Δ ⊢[PRAAx] lt (var 0) (minNat M₁ N₁) := Prf.hyp0
        have hkM : Δ ⊢[PRAAx] lt (var 0) M₁ := lt_of_lt_of_le hltMin (minNat_le_left M₁ N₁)
        have hkN : Δ ⊢[PRAAx] lt (var 0) N₁ := lt_of_lt_of_le hltMin (minNat_le_right M₁ N₁)
        have hle : Δ ⊢[PRAAx] le (var 0) (minNat M₁ N₁) := le_of_lt hltMin
        have hih : Δ ⊢[PRAAx] smithInv p₁ A₁ M₁ N₁ (smithState p₁ A₁ M₁ N₁ (var 0)) (var 0) :=
          Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) hle
        have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
          simpa only [Δ, p₁, Fm.shift, AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using
            hp.shift.wk.wk
        have hpres := smithOneStep_preserves p₁ A₁ M₁ N₁ (var 0) (smithState p₁ A₁ M₁ N₁ (var 0))
          hp₁ hkM hkN hih
        exact smithInv_congr_st (smithState_succ p₁ A₁ M₁ N₁ (var 0)).eqSymm hpres
      simpa only [p₁, A₁, M₁, N₁, subst_smithStepInvFm, hrepl p, hrepl A, hrepl M, hrepl N,
        Syn.subst_var, Syn.repl, Fin.cases_zero] using hstep
  have hit := hall.allE k
  have hit' : Γ ⊢[PRAAx] smithStepInvFm p A M N k := by
    rw [formula_smithStepInvB] at hit
    simpa only [p₁, A₁, M₁, N₁, subst_smithStepInvFm, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using hit
  exact Prf.impE hit' hk

/-- Main rectangular `p`-local Smith Normal Form invariant theorem. -/
theorem local_smith_normal_form (p A M N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A M N) :
    Γ ⊢[PRAAx] smithInv p A M N (smithFinal p A M N) (minNat M N) :=
  smithState_inv p A M N (minNat M N) hp hA (le_refl (minNat M N))

theorem local_smith_unimodular_left (p A M N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A M N) :
    Γ ⊢[PRAAx] unimodular p (smithL p A M N) (smithLinv p A M N) M :=
  (local_smith_normal_form p A M N hp hA).andE₁

theorem local_smith_unimodular_right (p A M N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A M N) :
    Γ ⊢[PRAAx] unimodular p (smithR p A M N) (smithRinv p A M N) N :=
  (local_smith_normal_form p A M N hp hA).andE₂.andE₁

theorem local_smith_integral (p A M N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A M N) :
    Γ ⊢[PRAAx] integralRect p (smithS p A M N) M N :=
  (local_smith_normal_form p A M N hp hA).andE₂.andE₂.andE₁

theorem local_smith_factorization (p A M N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A M N) :
    Γ ⊢[PRAAx] matEq (smithS p A M N)
      (matMul (matMul (smithL p A M N) A M M N) (smithR p A M N) M N N) M N :=
  (local_smith_normal_form p A M N hp hA).andE₂.andE₂.andE₂.andE₁

theorem local_smith_off_diag_zero (p A M N i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] rationalEq (cell (smithS p A M N) i j) scalarZero := by
  have hPref := (local_smith_normal_form p A M N hp hA).andE₂.andE₂.andE₂.andE₂.andE₁
  have hpref : Γ ⊢[PRAAx] lt i (minNat M N) ⋎ lt j (minNat M N) :=
    .orE (minNat_eq_or M N)
      (.orI₁ (lt_congr (.eqRefl i) Prf.hyp0.eqSymm hi.wk))
      (.orI₂ (lt_congr (.eqRefl j) Prf.hyp0.eqSymm hj.wk))
  exact smithPrefixZero_at hPref hi hj hpref hne

theorem local_smith_div_chain (p A M N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A M N) :
    Γ ⊢[PRAAx] smithDivChain p M N (smithS p A M N) (minNat M N) :=
  (local_smith_normal_form p A M N hp hA).andE₂.andE₂.andE₂.andE₂.andE₂

theorem local_smith_diag_div (p A M N t i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A M N)
    (ht : Γ ⊢[PRAAx] lt t (minNat M N)) (hi : Γ ⊢[PRAAx] lt i (minNat M N))
    (hti : Γ ⊢[PRAAx] le t i) :
    Γ ⊢[PRAAx] atLeast p (value p (cell (smithS p A M N) t t)) (cell (smithS p A M N) i i) ⋏
      (rationalEq (cell (smithS p A M N) t t) scalarZero ⟶
        rationalEq (cell (smithS p A M N) i i) scalarZero) :=
  smithDivChain_at (local_smith_div_chain p A M N hp hA) ht
    (lt_of_lt_of_le hi (minNat_le_left M N))
    (lt_of_lt_of_le hi (minNat_le_right M N)) hti hti

/-! ## Section 4: Diagonal matrices, determinants, and prime valuations -/

/-- `A` is an `m × m` diagonal matrix (all off-diagonal entries `i ≠ j` are `~ 0`). -/
def isDiagMat (A m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
      neg (var 1 ≐ var 0) ⟶
      rationalEq (cell (Syn.shift (Syn.shift A)) (var 1) (var 0)) scalarZero))

ipra_subst isDiagMat [Syn.subst_shift, Syn.shift_subst]

theorem isDiagMat_at {A m i j : PTm n} (h : Γ ⊢[PRAAx] isDiagMat A m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] rationalEq (cell A i j) scalarZero := by
  have h1 : Γ ⊢[PRAAx] lt i m ⟶ .all (lt (var 0) (Syn.shift m) ⟶
      neg (Syn.shift i ≐ var 0) ⟶
      rationalEq (cell (Syn.shift A) (Syn.shift i) (var 0)) scalarZero) := by
    simpa only [isDiagMat, Fm.subst_imp, Fm.subst_all, subst_neg, Fm.subst_eq, subst_lt,
      RationalArgmin.subst_rationalEq, subst_cell, subst_scalarZero, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift, Syn.up_zero,
      RationalMatrixAlgebra.subst_up_shift, fin_succ_zero, up_inst_zero, up_inst_one] using h.allE i
  have h2 := (Prf.impE h1 hi).allE j
  have h3 : Γ ⊢[PRAAx] lt j m ⟶ neg (i ≐ j) ⟶ rationalEq (cell A i j) scalarZero := by
    simpa only [Fm.subst_imp, subst_neg, Fm.subst_eq, subst_lt,
      RationalArgmin.subst_rationalEq, subst_cell, subst_scalarZero, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using h2
  exact .impE (.impE h3 hj) hne

theorem isDiagMat_intro (A m : PTm n)
    (h : let m₂ := Syn.shift (Syn.shift m)
      let A₂ := Syn.shift (Syn.shift A)
      let Δ := neg (var 1 ≐ var 0) :: lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
      Δ ⊢[PRAAx] rationalEq (cell A₂ (var 1) (var 0)) scalarZero) :
    Γ ⊢[PRAAx] isDiagMat A m := by
  refine .allI (.impI (.allI (.impI (.impI ?_))))
  simpa only [List.map_cons, List.map_map, Fm.shift, Function.comp_apply, subst_lt,
    Syn.subst_var, subst_succ_eq_shift, fin_succ_zero] using h

theorem isDiagMat_smithS (p A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A m m) :
    Γ ⊢[PRAAx] isDiagMat (smithS p A m m) m := by
  refine isDiagMat_intro (smithS p A m m) m ?_
  let m₂ := Syn.shift (Syn.shift m)
  let p₂ := Syn.shift (Syn.shift p)
  let A₂ := Syn.shift (Syn.shift A)
  let Δ := neg (var 1 ≐ var 0) :: lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply,
      AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.shift.wk.wk.wk
  have hA₂ : Δ ⊢[PRAAx] integralRect p₂ A₂ m₂ m₂ := by
    simpa only [Δ, p₂, A₂, m₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_integralRect, Syn.shift] using hA.shift.shift.wk.wk.wk
  have res := local_smith_off_diag_zero p₂ A₂ m₂ m₂ (var 1) (var 0) hp₂ hA₂
    Prf.hyp1.wk Prf.hyp1 Prf.hyp0
  simpa only [Δ, p₂, A₂, m₂, subst_smithS, Syn.shift] using res

private def diagEntryBody : PTm 2 := cell (var 1) (var 0) (var 0)

/-- Product of the diagonal entries `∏_{i < m} cell A i i`. -/
def diagProd (A m : PTm n) : PTm n := product diagEntryBody m A

ipra_subst diagProd [subst_product]

theorem diagProd_congr {A A' m m' : PTm n} (hA : Γ ⊢[PRAAx] A ≐ A')
    (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] diagProd A m ≐ diagProd A' m' := by
  ipra_congr (diagProd (var 0) (var 1) : PTm 2) with [hA, hm]

theorem diagProd_zero (A : PTm n) : Γ ⊢[PRAAx] diagProd A zero ≐ scalarOne :=
  product_zero diagEntryBody A

theorem diagProd_succ (A k : PTm n) :
    Γ ⊢[PRAAx] diagProd A (succ k) ≐ multiply (diagProd A k) (cell A k k) := by
  have hp := product_succ (Γ := Γ) diagEntryBody k A
  have hinst : inst2 diagEntryBody k A = cell A k k := by
    simp only [diagEntryBody, inst2, subst_cell, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  simpa only [diagProd, hinst] using hp

/-- Signed prime valuation body `v_p(cell A i i)` for `0 = i`, `1 = pairT p A`. -/
def diagValBody : ZB :=
  ⟨(value (fstT (var 1)) (cell (sndT (var 1)) (var 0) (var 0))).pos,
   (value (fstT (var 1)) (cell (sndT (var 1)) (var 0) (var 0))).neg⟩

/-- Sum of `p`-adic valuations along the first `m` diagonal entries `∑_{i < m} v_p(cell A i i)`. -/
def diagValSum (p A m : PTm n) : ZT n := diagValBody.sum m (pairT p A)

@[simp] theorem subst_diagValSum {l : ℕ} (σ : Fin n → PTm l) (p A m : PTm n) :
    (diagValSum p A m).subst σ = diagValSum (Syn.subst σ p) (Syn.subst σ A) (Syn.subst σ m) := by
  simp only [diagValSum, ZB.sum, ZT.subst, subst_ap2, subst_pairT]

private theorem value_eq_congr {p p' x x' : PTm n} (hp : Γ ⊢[PRAAx] p ≐ p')
    (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] ZT.eq (value p x) (value p' x') := by
  have hpos : Γ ⊢[PRAAx] (value p x).pos ≐ (value p' x').pos := by
    ipra_congr ((value (var 0) (var 1)).pos : PTm 2) with [hp, hx]
      using [subst_numeratorOf, Foundations.GapDecision.subst_zabs,
        AnalyticNumberTheory.FactorVector.subst_val]
  have hneg : Γ ⊢[PRAAx] (value p x).neg ≐ (value p' x').neg := by
    ipra_congr ((value (var 0) (var 1)).neg : PTm 2) with [hp, hx]
      using [subst_denominatorOf, AnalyticNumberTheory.FactorVector.subst_val]
  apply ZT.derive
  have epos := natEq hpos
  have eneg := natEq hneg
  simp only [ZT.toZ]
  linear_combination epos - eneg

private theorem diagValBody_at (p A k : PTm n) :
    ZT.toZ Γ (diagValBody.val k (pairT p A)) = ZT.toZ Γ (value p (cell A k k)) := by
  have hsub : diagValBody.val k (pairT p A) =
      value (fstT (pairT p A)) (cell (sndT (pairT p A)) k k) := by
    change ZT.subst ![k, pairT p A] (value (fstT (var 1)) (cell (sndT (var 1)) (var 0) (var 0))) = _
    rw [subst_value]
    simp only [subst_fstT, subst_sndT, subst_cell, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hsub]
  exact ZT.toZ_eq (value_eq_congr (fst_pair p A) (cell_congr (snd_pair p A) (.eqRefl k) (.eqRefl k)))

theorem toZ_diagValSum_zero (p A : PTm n) : ZT.toZ Γ (diagValSum p A zero) = 0 :=
  ZB.toZ_sum_zero diagValBody (pairT p A)

theorem toZ_diagValSum_succ (p A k : PTm n) :
    ZT.toZ Γ (diagValSum p A (succ k)) =
      ZT.toZ Γ (diagValSum p A k) + ZT.toZ Γ (value p (cell A k k)) := by
  rw [diagValSum, ZB.toZ_sum_succ diagValBody k (pairT p A), diagValBody_at p A k]
  rfl

theorem nonzero_or_rationalEq_zero (x : PTm n) :
    Γ ⊢[PRAAx] nonzero x ⋎ rationalEq x scalarZero :=
  .orE (zero_or_succ (zabs (numeratorOf x)))
    (.orI₂ (RationalDivision.rationalEq_zero_of_zabs_eq_zero Prf.hyp0))
    (.orI₁ (Order.zero_lt_of_eq_succ Prf.hyp0))

theorem nonzero_multiply_iff (a b : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (nonzero (multiply a b)) (nonzero a ⋏ nonzero b) := by
  refine .andI (.impI ?_) (.impI ?_)
  · refine .andI ?_ ?_
    · refine .orE (nonzero_or_rationalEq_zero a) Prf.hyp0 ?_
      have hmul0 := RationalDivision.multiply_rationalEq_congr (Γ := (rationalEq a scalarZero :: nonzero (multiply a b) :: Γ))
        Prf.hyp0 (rationalEq_refl b)
      have hz := rationalEq_trans (rationalEq_of_eq (multiply_zero_left b).eqSymm)
        (rationalEq_symm (rationalEq_of_eq hmul0))
      exact not_nonzero_of_rationalEq_zero (rationalEq_symm hz) Prf.hyp1
    · refine .orE (nonzero_or_rationalEq_zero b) Prf.hyp0 ?_
      have hmul0 := RationalDivision.multiply_rationalEq_congr (Γ := (rationalEq b scalarZero :: nonzero (multiply a b) :: Γ))
        (rationalEq_refl a) Prf.hyp0
      have hz := rationalEq_trans (rationalEq_of_eq (multiply_zero_right a).eqSymm)
        (rationalEq_symm (rationalEq_of_eq hmul0))
      exact not_nonzero_of_rationalEq_zero (rationalEq_symm hz) Prf.hyp1
  · exact (value_multiply two a b prime_two Prf.hyp0.andE₁ Prf.hyp0.andE₂).andE₁

private theorem succ_eq_add_one (k : PTm n) : Γ ⊢[PRAAx] k + one ≐ succ k :=
  (add_succ k zero).eqTrans (congrSucc (add_zero k))

/-- Determinant of an `m × m` diagonal matrix equals the product of its diagonal entries. -/
theorem determinant_diag_eq_prod (A m : PTm n) (hdiag : Γ ⊢[PRAAx] isDiagMat A m) :
    Γ ⊢[PRAAx] rationalEq (determinant A m) (diagProd A m) := by
  let invFm := le (var 0) (Syn.shift m) ⟶
    rationalEq (determinant (Syn.shift A) (var 0)) (diagProd (Syn.shift A) (var 0))
  have hall : Γ ⊢[PRAAx] .all invFm := by
    ipra_qfind (by trivial)
      [invFm, Fm.subst_imp, subst_le, RationalArgmin.subst_rationalEq, subst_determinant, subst_diagProd]
    · refine .impI ?_
      exact rationalEq_trans (empty_determinant A).wk (rationalEq_of_eq (diagProd_zero A).eqSymm)
    · refine .impI ?_
      let A₁ := Syn.shift A
      let m₁ := Syn.shift m
      let Δ := le (succ (var 0)) m₁ :: invFm :: Γ.map Fm.shift
      have hkltm : Δ ⊢[PRAAx] lt (var 0) m₁ := Prf.hyp0
      have hkem : Δ ⊢[PRAAx] le (var 0) m₁ := le_of_lt hkltm
      have hih : Δ ⊢[PRAAx] rationalEq (determinant A₁ (var 0)) (diagProd A₁ (var 0)) :=
        Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) hkem
      have hdiag₁ : Δ ⊢[PRAAx] isDiagMat A₁ m₁ := by
        simpa only [Δ, A₁, m₁, Fm.shift, subst_isDiagMat, Syn.shift] using hdiag.shift.wk.wk
      let d := cell A₁ (var 0) (var 0)
      let B := extendDiag1 d (identityMat zero) zero zero
      have hB : Δ ⊢[PRAAx] rationalEq (determinant B one) d := by
        have h1 := determinant_extendDiag1 (Γ := Δ) d (identityMat zero) zero
        have h2 := rationalEq_multiply_congr (rationalEq_refl d)
          (empty_determinant (Γ := Δ) (identityMat zero))
        have h3 : Δ ⊢[PRAAx] _ := rationalEq_trans (rationalEq_of_eq (multiply_one_right d))
          (rationalEq_recode d)
        exact rationalEq_trans h1 (rationalEq_trans h2 h3)
      have hmat : Δ ⊢[PRAAx] matEq A₁ (blockDiagMat A₁ B (var 0) one) ((var 0) + one) ((var 0) + one) := by
        refine matEq_intro _ _ _ _ ?_
        let A₃ := Syn.shift (Syn.shift A₁)
        let m₃ := Syn.shift (Syn.shift m₁)
        let d₃ := cell A₃ (var 2) (var 2)
        let B₃ := extendDiag1 d₃ (identityMat zero) zero zero
        let E := lt (var 0) (var 2 + one) :: lt (var 1) (var 2 + one) :: Δ.map (Fm.shift ∘ Fm.shift)
        have hgoal : E ⊢[PRAAx] rationalEq (cell A₃ (var 1) (var 0))
            (cell (blockDiagMat A₃ B₃ (var 2) one) (var 1) (var 0)) := by
          have hm₃ : E ⊢[PRAAx] lt (var 2) m₃ := by
            simpa only [E, m₃, List.map_map, Function.comp_apply, Syn.shift, Syn.subst_var,
              fin_succ_zero, fin_succ_one] using (Order.shift_lt (Order.shift_lt hkltm)).wk.wk
          have hdiag₃ : E ⊢[PRAAx] isDiagMat A₃ m₃ := by
            simpa only [E, A₃, m₃, Fm.shift, List.map_map, Function.comp_apply,
              subst_isDiagMat, Syn.shift] using hdiag₁.shift.shift.wk.wk
          have hiE : E ⊢[PRAAx] lt (var 1) (var 2 + one) := Prf.hyp1
          have hjE : E ⊢[PRAAx] lt (var 0) (var 2 + one) := Prf.hyp0
          have hiSucc : E ⊢[PRAAx] lt (var 1) (succ (var 2)) :=
            lt_congr (.eqRefl (var 1)) (succ_eq_add_one (var 2)) hiE
          have hjSucc : E ⊢[PRAAx] lt (var 0) (succ (var 2)) :=
            lt_congr (.eqRefl (var 0)) (succ_eq_add_one (var 2)) hjE
          have him : E ⊢[PRAAx] lt (var 1) m₃ := lt_of_le_of_lt (Order.le_of_lt_succ hiSucc) hm₃
          have hjm : E ⊢[PRAAx] lt (var 0) m₃ := lt_of_le_of_lt (Order.le_of_lt_succ hjSucc) hm₃
          refine .orE (lt_or_le (var 1) (var 2)) ?_ ?_
          · refine .orE (lt_or_le (var 0) (var 2)) ?_ ?_
            · let Δtl := (lt (var 0) (var 2) :: lt (var 1) (var 2) :: E)
              have hbl := blockDiagMat_tl A₃ B₃ (var 2) one (var 1) (var 0)
                (Prf.hyp1 : Δtl ⊢[PRAAx] _) (Prf.hyp0 : Δtl ⊢[PRAAx] _)
              exact rationalEq_of_eq hbl.eqSymm
            · let Δtr := (le (var 2) (var 0) :: lt (var 1) (var 2) :: E)
              have hlt : Δtr ⊢[PRAAx] lt (var 1) (var 0) := lt_of_lt_of_le Prf.hyp1 Prf.hyp0
              have hne : Δtr ⊢[PRAAx] neg (var 1 ≐ var 0) :=
                .impI (lt_irrefl (var 0) _ (lt_congr Prf.hyp0 (.eqRefl (var 0)) hlt.wk))
              have hA0 := isDiagMat_at (hdiag₃.wk.wk : Δtr ⊢[PRAAx] _) him.wk.wk hjm.wk.wk hne
              have hB0 := blockDiagMat_tr A₃ B₃ (var 2) one (var 1) (var 0)
                (Prf.hyp1 : Δtr ⊢[PRAAx] _) (Prf.hyp0 : Δtr ⊢[PRAAx] _) hjE.wk.wk
              exact rationalEq_trans hA0 (rationalEq_of_eq hB0.eqSymm)
          · refine .orE (lt_or_le (var 0) (var 2)) ?_ ?_
            · let Δbl' := (lt (var 0) (var 2) :: le (var 2) (var 1) :: E)
              have hlt : Δbl' ⊢[PRAAx] lt (var 0) (var 1) := lt_of_lt_of_le Prf.hyp0 Prf.hyp1
              have hne : Δbl' ⊢[PRAAx] neg (var 1 ≐ var 0) :=
                .impI (lt_irrefl (var 1) _ (lt_congr Prf.hyp0.eqSymm (.eqRefl (var 1)) hlt.wk))
              have hA0 := isDiagMat_at (hdiag₃.wk.wk : Δbl' ⊢[PRAAx] _) him.wk.wk hjm.wk.wk hne
              have hB0 := blockDiagMat_bl A₃ B₃ (var 2) one (var 1) (var 0)
                (Prf.hyp1 : Δbl' ⊢[PRAAx] _) hiE.wk.wk (Prf.hyp0 : Δbl' ⊢[PRAAx] _)
              exact rationalEq_trans hA0 (rationalEq_of_eq hB0.eqSymm)
            · let Δbr := (le (var 2) (var 0) :: le (var 2) (var 1) :: E)
              have hik : Δbr ⊢[PRAAx] var 1 ≐ var 2 :=
                le_antisymm (Order.le_of_lt_succ hiSucc.wk.wk) Prf.hyp1
              have hjk : Δbr ⊢[PRAAx] var 0 ≐ var 2 :=
                le_antisymm (Order.le_of_lt_succ hjSucc.wk.wk) Prf.hyp0
              have hm1 : Δbr ⊢[PRAAx] monus (var 1) (var 2) ≐ zero :=
                (congrMonus hik (.eqRefl (var 2))).eqTrans (monus_self (var 2))
              have hm0 : Δbr ⊢[PRAAx] monus (var 0) (var 2) ≐ zero :=
                (congrMonus hjk (.eqRefl (var 2))).eqTrans (monus_self (var 2))
              have hBbr := blockDiagMat_br A₃ B₃ (var 2) one (var 1) (var 0)
                (Prf.hyp1 : Δbr ⊢[PRAAx] _) hiE.wk.wk (Prf.hyp0 : Δbr ⊢[PRAAx] _) hjE.wk.wk
              have hB00 := (cell_congr (.eqRefl B₃) hm1 hm0).eqTrans
                (extendDiag1_zero_zero d₃ (identityMat zero) zero zero)
              have hAd : Δbr ⊢[PRAAx] cell A₃ (var 1) (var 0) ≐ d₃ :=
                cell_congr (.eqRefl A₃) hik hjk
              exact rationalEq_of_eq (hAd.eqTrans (hBbr.eqTrans hB00).eqSymm)
        simpa only [E, A₃, B₃, d₃, B, d, subst_blockDiagMat, subst_extendDiag1, subst_identityMat,
          PTm.subst_add, subst_cell, subst_one, ConciseIPRA.PTm.subst_zero,
          Syn.shift, Syn.subst_var, fin_succ_zero, fin_succ_one] using hgoal
      have hdet1 : Δ ⊢[PRAAx] _ := rationalEq_of_eq (determinant_congr (.eqRefl A₁) (succ_eq_add_one (var 0)).eqSymm)
      have hdet2 := determinant_congr_matEq A₁ (blockDiagMat A₁ B (var 0) one) ((var 0) + one) hmat
      have hdet3 : Δ ⊢[PRAAx] _ := determinant_blockDiag A₁ B (var 0) one
      have hdet4 := rationalEq_multiply_congr hih hB
      have hdet5 : Δ ⊢[PRAAx] _ := rationalEq_of_eq (diagProd_succ A₁ (var 0)).eqSymm
      exact rationalEq_trans hdet1 (rationalEq_trans hdet2 (rationalEq_trans hdet3 (rationalEq_trans hdet4 hdet5)))
  have hInst : Γ ⊢[PRAAx] le m m ⟶ rationalEq (determinant A m) (diagProd A m) := by
    simpa only [invFm, Fm.subst_imp, subst_le, RationalArgmin.subst_rationalEq,
      subst_determinant, subst_diagProd, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using hall.allE m
  exact Prf.impE hInst (le_refl m)

/-- Product of diagonal entries is nonzero iff every diagonal entry below `m` is nonzero. -/
theorem diagProd_nonzero_iff (A m : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (nonzero (diagProd A m))
      (.all (lt (var 0) (Syn.shift m) ⟶ nonzero (cell (Syn.shift A) (var 0) (var 0)))) := by
  refine .andI (.impI ?_) (.impI ?_)
  · refine .allI (.impI ?_)
    simp only [List.map_cons, Fm.shift, subst_nonzero, subst_diagProd]
    let A₁ := Syn.shift A
    let m₁ := Syn.shift m
    let Δ := lt (var 0) m₁ :: nonzero (diagProd A₁ m₁) :: Γ.map Fm.shift
    refine .orE (nonzero_or_rationalEq_zero (cell A₁ (var 0) (var 0))) Prf.hyp0 ?_
    let Δz := rationalEq (cell A₁ (var 0) (var 0)) scalarZero :: Δ
    let A₂ := Syn.shift A₁
    let invFm := lt (Syn.shift (var 0)) (var 0) ⟶
      rationalEq (diagProd A₂ (var 0)) scalarZero
    have hzAll : Δz ⊢[PRAAx] .all invFm := by
      ipra_qfind (by trivial)
        [invFm, A₂, Fm.subst_imp, subst_lt, RationalArgmin.subst_rationalEq,
         subst_diagProd, subst_scalarZero]
      · refine .impI (lt_zero_absurd _ Prf.hyp0)
      · refine .impI ?_
        let Δs := lt (var 1) (succ (var 0)) :: invFm :: Δz.map Fm.shift
        have hstep : Δs ⊢[PRAAx] rationalEq (diagProd A₂ (succ (var 0))) scalarZero := by
          refine .orE (Order.lt_succ_cases (Prf.hyp0 : Δs ⊢[PRAAx] _)) ?_ ?_
          · have hih : (lt (var 1) (var 0) :: Δs) ⊢[PRAAx] rationalEq (diagProd A₂ (var 0)) scalarZero :=
              Prf.impE (Prf.hyp1.wk : (lt (var 1) (var 0) :: Δs) ⊢[PRAAx] _) Prf.hyp0
            have hm := rationalEq_multiply_congr hih (rationalEq_refl (cell A₂ (var 0) (var 0)))
            have h0 := rationalEq_trans (rationalEq_of_eq (diagProd_succ A₂ (var 0)))
              (rationalEq_trans hm (rationalEq_of_eq (multiply_zero_left _)))
            exact h0
          · have hzCell : ((var 1 ≐ var 0) :: Δs) ⊢[PRAAx]
                rationalEq (cell A₂ (var 0) (var 0)) scalarZero := by
              have hc : ((var 1 ≐ var 0) :: Δs) ⊢[PRAAx]
                  rationalEq (cell A₂ (var 1) (var 1)) scalarZero := by
                simpa only [Δs, Δz, A₂, Fm.shift, RationalArgmin.subst_rationalEq, subst_cell,
                  subst_scalarZero, Syn.subst_var, subst_succ_eq_shift, fin_succ_zero] using
                  (Prf.hyp0 : Δz ⊢[PRAAx] _).shift.wk.wk.wk
              exact rationalEq_trans (rationalEq_of_eq (cell_congr (.eqRefl A₂) Prf.hyp0.eqSymm Prf.hyp0.eqSymm)) hc
            have hm := rationalEq_multiply_congr (rationalEq_refl (diagProd A₂ (var 0))) hzCell
            exact rationalEq_trans (rationalEq_of_eq (diagProd_succ A₂ (var 0)))
              (rationalEq_trans hm (rationalEq_of_eq (multiply_zero_right _)))
        exact hstep
    have hzInst : Δz ⊢[PRAAx] rationalEq (diagProd A₁ m₁) scalarZero := by
      have hlt : Δz ⊢[PRAAx] lt (var 0) m₁ := Prf.hyp1
      have h1 : Δz ⊢[PRAAx] lt (var 0) m₁ ⟶ rationalEq (diagProd A₁ m₁) scalarZero := by
        simpa only [invFm, A₂, Fm.subst_imp, subst_lt, RationalArgmin.subst_rationalEq,
          subst_diagProd, subst_scalarZero, Syn.subst_var, Syn.inst_zero,
          Syn.subst_inst_shift] using hzAll.allE m₁
      exact Prf.impE h1 hlt
    have hnzProd : Δz ⊢[PRAAx] nonzero (diagProd A₁ m₁) := (Prf.hyp1 : Δ ⊢[PRAAx] _).wk
    exact not_nonzero_of_rationalEq_zero hzInst hnzProd
  · let invFm := le (var 0) (Syn.shift m) ⟶ nonzero (diagProd (Syn.shift A) (var 0))
    have hall : (.all (lt (var 0) (Syn.shift m) ⟶ nonzero (cell (Syn.shift A) (var 0) (var 0))) :: Γ) ⊢[PRAAx]
        .all invFm := by
      ipra_qfind (by trivial)
        [invFm, Fm.subst_imp, subst_le, subst_nonzero, subst_diagProd]
      · refine .impI ?_
        have h1 : (le zero m :: .all (lt (var 0) (Syn.shift m) ⟶ nonzero (cell (Syn.shift A) (var 0) (var 0))) :: Γ) ⊢[PRAAx]
            nonzero (scalarOne : PTm n) := (value_one two prime_two).andE₁
        exact nonzero_of_rationalEq h1 (rationalEq_of_eq (diagProd_zero A))
      · refine .impI ?_
        let A₁ := Syn.shift A
        let m₁ := Syn.shift m
        let H : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
          nonzero (cell (Syn.shift A) (var 0) (var 0)))
        let Δ := le (succ (var 0)) m₁ :: invFm :: H.shift :: Γ.map Fm.shift
        have hltm : Δ ⊢[PRAAx] lt (var 0) m₁ := Prf.hyp0
        have hih : Δ ⊢[PRAAx] nonzero (diagProd A₁ (var 0)) :=
          Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_of_lt hltm)
        have hAll₁ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₁) ⟶
            nonzero (cell (Syn.shift A₁) (var 0) (var 0))) := by
          simpa only [Δ, H, A₁, m₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_nonzero,
            subst_cell, Syn.subst_var, Syn.up_zero, RationalMatrixAlgebra.subst_up_shift,
            subst_succ_eq_shift] using (Prf.hyp1.wk : Δ ⊢[PRAAx] _)
        have hcell : Δ ⊢[PRAAx] nonzero (cell A₁ (var 0) (var 0)) := by
          have hallE : Δ ⊢[PRAAx] lt (var 0) m₁ ⟶ nonzero (cell A₁ (var 0) (var 0)) := by
            simpa only [Fm.subst_imp, subst_lt, subst_nonzero, subst_cell, Syn.subst_var,
              Syn.inst_zero, Syn.subst_inst_shift] using hAll₁.allE (var 0)
          exact Prf.impE hallE hltm
        have hprod := (nonzero_multiply_iff (diagProd A₁ (var 0)) (cell A₁ (var 0) (var 0))).iffMpr
          (.andI hih hcell)
        exact nonzero_of_rationalEq hprod (rationalEq_of_eq (diagProd_succ A₁ (var 0)))
    have hInst : (.all (lt (var 0) (Syn.shift m) ⟶ nonzero (cell (Syn.shift A) (var 0) (var 0))) :: Γ) ⊢[PRAAx]
        le m m ⟶ nonzero (diagProd A m) := by
      simpa only [invFm, Fm.subst_imp, subst_le, subst_nonzero, subst_diagProd, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift] using hall.allE m
    exact Prf.impE hInst (le_refl m)

/-- If every diagonal entry `< m` is nonzero, the diagonal product is nonzero and its
`p`-adic valuation equals the sum of the diagonal `p`-adic valuations. -/
theorem diagProd_val (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hnz : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ nonzero (cell (Syn.shift A) (var 0) (var 0)))) :
    Γ ⊢[PRAAx] nonzero (diagProd A m) ⋏ ZT.eq (value p (diagProd A m)) (diagValSum p A m) := by
  let invFm := le (var 0) (Syn.shift m) ⟶
    nonzero (diagProd (Syn.shift A) (var 0)) ⋏
      ZT.eq (value (Syn.shift p) (diagProd (Syn.shift A) (var 0))) (diagValSum (Syn.shift p) (Syn.shift A) (var 0))
  have hall : Γ ⊢[PRAAx] .all invFm := by
    ipra_qfind (by trivial)
      [invFm, Fm.subst_imp, Fm.subst_and, subst_le, subst_nonzero, ZT.subst_eq, subst_value,
       subst_diagProd, subst_diagValSum]
    · refine .impI ?_
      let Δ₀ := le zero m :: Γ
      have hp₀ : Δ₀ ⊢[PRAAx] prime p := hp.wk
      have hv1 := value_one p hp₀
      have hc := congr_value p (diagProd A zero) scalarOne hp₀ hv1.andE₁
        (rationalEq_of_eq (diagProd_zero A))
      refine .andI hc.andE₁ (ZT.derive ?_)
      rw [ZT.toZ_eq hc.andE₂, ZT.toZ_eq hv1.andE₂, toZ_diagValSum_zero, ZT.toZ_ofNat]
      simp only [Q.mk_zero, map_zero]
    · refine .impI ?_
      let p₁ := Syn.shift p
      let A₁ := Syn.shift A
      let m₁ := Syn.shift m
      let Δ := le (succ (var 0)) m₁ :: invFm :: Γ.map Fm.shift
      have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
        simpa only [Δ, p₁, Fm.shift, AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using
          hp.shift.wk.wk
      have hnz₁ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₁) ⟶
          nonzero (cell (Syn.shift A₁) (var 0) (var 0))) := by
        simpa only [Δ, A₁, m₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_nonzero,
          subst_cell, Syn.subst_var, Syn.up_zero, RationalMatrixAlgebra.subst_up_shift,
          subst_succ_eq_shift] using hnz.shift.wk.wk
      have hltm : Δ ⊢[PRAAx] lt (var 0) m₁ := Prf.hyp0
      have hih : Δ ⊢[PRAAx] nonzero (diagProd A₁ (var 0)) ⋏
          ZT.eq (value p₁ (diagProd A₁ (var 0))) (diagValSum p₁ A₁ (var 0)) :=
        Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_of_lt hltm)
      have hcell : Δ ⊢[PRAAx] nonzero (cell A₁ (var 0) (var 0)) := by
        have h1 : Δ ⊢[PRAAx] lt (var 0) m₁ ⟶ nonzero (cell A₁ (var 0) (var 0)) := by
          simpa only [Fm.subst_imp, subst_lt, subst_nonzero, subst_cell, Syn.subst_var,
            Syn.inst_zero, Syn.subst_inst_shift] using hnz₁.allE (var 0)
        exact Prf.impE h1 hltm
      have hmul := value_multiply p₁ (diagProd A₁ (var 0)) (cell A₁ (var 0) (var 0)) hp₁ hih.andE₁ hcell
      have hc := congr_value p₁ (diagProd A₁ (succ (var 0)))
        (multiply (diagProd A₁ (var 0)) (cell A₁ (var 0) (var 0))) hp₁ hmul.andE₁
        (rationalEq_of_eq (diagProd_succ A₁ (var 0)))
      refine .andI hc.andE₁ (ZT.derive ?_)
      rw [ZT.toZ_eq hc.andE₂, ZT.toZ_eq hmul.andE₂, ZT.toZ_add, ZT.toZ_eq hih.andE₂,
        toZ_diagValSum_succ]
  have hInst : Γ ⊢[PRAAx] le m m ⟶
      nonzero (diagProd A m) ⋏ ZT.eq (value p (diagProd A m)) (diagValSum p A m) := by
    simpa only [invFm, Fm.subst_imp, Fm.subst_and, subst_le, subst_nonzero, ZT.subst_eq,
      subst_value, subst_diagProd, subst_diagValSum, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using hall.allE m
  exact Prf.impE hInst (le_refl m)

/-- For any diagonal `m × m` matrix with all diagonal entries `< m` nonzero, its determinant is
nonzero and has `p`-adic valuation equal to `diagValSum p A m`. -/
theorem determinant_diag_val (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hdiag : Γ ⊢[PRAAx] isDiagMat A m)
    (hnz : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ nonzero (cell (Syn.shift A) (var 0) (var 0)))) :
    Γ ⊢[PRAAx] nonzero (determinant A m) ⋏ ZT.eq (value p (determinant A m)) (diagValSum p A m) := by
  have hpv := diagProd_val p A m hp hnz
  have hdet := determinant_diag_eq_prod A m hdiag
  have hc := congr_value p (determinant A m) (diagProd A m) hp hpv.andE₁ hdet
  refine .andI hc.andE₁ (ZT.derive ?_)
  exact (ZT.toZ_eq hc.andE₂).trans (ZT.toZ_eq hpv.andE₂)

/-- Determinant factorization for a square `m × m` matrix `A` under `p`-local Smith Normal Form. -/
theorem local_smith_square_det_eq (p A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A m m) :
    Γ ⊢[PRAAx] rationalEq (determinant (smithS p A m m) m)
      (multiply (multiply (determinant (smithL p A m m) m) (determinant A m))
        (determinant (smithR p A m m) m)) := by
  have hfac := local_smith_factorization p A m m hp hA
  have h1 := determinant_congr_matEq _ _ m hfac
  have h2 := determinant_matMul (Γ := Γ) (matMul (smithL p A m m) A m m m) (smithR p A m m) m
  have h3 := rationalEq_multiply_congr (determinant_matMul (Γ := Γ) (smithL p A m m) A m)
    (rationalEq_refl (determinant (smithR p A m m) m))
  exact rationalEq_trans h1 (rationalEq_trans h2 h3)

/-- Square matrix `A` has nonzero determinant iff every diagonal entry `< m` of `smithS p A m m`
is nonzero. -/
theorem local_smith_square_nonzero_iff (p A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A m m) :
    Γ ⊢[PRAAx] Fm.iff (nonzero (determinant A m))
      (.all (lt (var 0) (Syn.shift m) ⟶ nonzero (cell (Syn.shift (smithS p A m m)) (var 0) (var 0)))) := by
  let S := smithS p A m m
  let L := smithL p A m m
  let R := smithR p A m m
  have hLunit := unimodular_det_unit p L (smithLinv p A m m) m hp
    (local_smith_unimodular_left p A m m hp hA)
  have hRunit := unimodular_det_unit p R (smithRinv p A m m) m hp
    (local_smith_unimodular_right p A m m hp hA)
  have hdetEq := local_smith_square_det_eq p A m hp hA
  have hdiagProd := determinant_diag_eq_prod S m (isDiagMat_smithS p A m hp hA)
  have hprodIff := diagProd_nonzero_iff (Γ := Γ) S m
  refine .andI (.impI ?_) (.impI ?_)
  · have hLA : (nonzero (determinant A m) :: Γ) ⊢[PRAAx]
        nonzero (multiply (determinant L m) (determinant A m)) :=
      (nonzero_multiply_iff (determinant L m) (determinant A m)).iffMpr
        (.andI hLunit.andE₁.wk Prf.hyp0)
    have hLAR : (nonzero (determinant A m) :: Γ) ⊢[PRAAx]
        nonzero (multiply (multiply (determinant L m) (determinant A m)) (determinant R m)) :=
      (nonzero_multiply_iff _ (determinant R m)).iffMpr (.andI hLA hRunit.andE₁.wk)
    have hSdet : (nonzero (determinant A m) :: Γ) ⊢[PRAAx] nonzero (determinant S m) :=
      nonzero_of_rationalEq hLAR hdetEq.wk
    have hSprod : (nonzero (determinant A m) :: Γ) ⊢[PRAAx] nonzero (diagProd S m) :=
      nonzero_of_rationalEq hSdet (rationalEq_symm hdiagProd.wk)
    exact hprodIff.wk.iffMp hSprod
  · have hSprod := hprodIff.wk.iffMpr Prf.hyp0
    have hSdet := nonzero_of_rationalEq hSprod hdiagProd.wk
    have hLAR := nonzero_of_rationalEq hSdet (rationalEq_symm hdetEq.wk)
    have hLA := ((nonzero_multiply_iff _ (determinant R m)).iffMp hLAR).andE₁
    exact ((nonzero_multiply_iff (determinant L m) (determinant A m)).iffMp hLA).andE₂

/-- For any `p`-integral square matrix `A` with nonzero determinant, `smithS p A m m` has nonzero
determinant and `v_p(det A) = ∑_{i < m} v_p(cell (smithS p A m m) i i)`. -/
theorem local_smith_square_det_val (p A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A m m)
    (hdetA : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] nonzero (determinant (smithS p A m m) m) ⋏
      ZT.eq (value p (determinant A m)) (diagValSum p (smithS p A m m) m) := by
  let S := smithS p A m m
  let L := smithL p A m m
  let R := smithR p A m m
  have hLunit := unimodular_det_unit p L (smithLinv p A m m) m hp
    (local_smith_unimodular_left p A m m hp hA)
  have hRunit := unimodular_det_unit p R (smithRinv p A m m) m hp
    (local_smith_unimodular_right p A m m hp hA)
  have hnzDiag := (local_smith_square_nonzero_iff p A m hp hA).iffMp hdetA
  have hSval := determinant_diag_val p S m hp (isDiagMat_smithS p A m hp hA) hnzDiag
  have hmulLA := value_multiply p (determinant L m) (determinant A m) hp hLunit.andE₁ hdetA
  have hmulLAR := value_multiply p (multiply (determinant L m) (determinant A m))
    (determinant R m) hp hmulLA.andE₁ hRunit.andE₁
  have hdetEq := local_smith_square_det_eq p A m hp hA
  have hc := congr_value p (determinant S m)
    (multiply (multiply (determinant L m) (determinant A m)) (determinant R m))
    hp hmulLAR.andE₁ hdetEq
  refine .andI hSval.andE₁ (ZT.derive ?_)
  have eL := ZT.toZ_eq hLunit.andE₂
  have eR := ZT.toZ_eq hRunit.andE₂
  have e0 : ZT.toZ Γ (ZT.ofNat zero) = 0 := by
    simp only [ZT.ofNat, ZT.toZ, Q.mk_zero, map_zero, sub_self]
  have eLA := ZT.toZ_eq hmulLA.andE₂
  have eLAR := ZT.toZ_eq hmulLAR.andE₂
  have eC := ZT.toZ_eq hc.andE₂
  have eS := ZT.toZ_eq hSval.andE₂
  calc
    ZT.toZ Γ (value p (determinant A m))
        = 0 + ZT.toZ Γ (value p (determinant A m)) := by ring
    _ = ZT.toZ Γ (value p (determinant L m)) + ZT.toZ Γ (value p (determinant A m)) := by
          rw [eL, e0]
    _ = ZT.toZ Γ (value p (multiply (determinant L m) (determinant A m))) := by
          rw [eLA, ZT.toZ_add]
    _ = ZT.toZ Γ (value p (multiply (determinant L m) (determinant A m))) + 0 := by ring
    _ = ZT.toZ Γ (value p (multiply (determinant L m) (determinant A m))) +
          ZT.toZ Γ (value p (determinant R m)) := by
          rw [eR, e0]
    _ = ZT.toZ Γ (value p (multiply (multiply (determinant L m) (determinant A m))
          (determinant R m))) := by
          rw [eLAR, ZT.toZ_add]
    _ = ZT.toZ Γ (value p (determinant S m)) := eC.symm
    _ = ZT.toZ Γ (diagValSum p S m) := eS

#print axioms smithState_inv
#print axioms local_smith_normal_form
#print axioms local_smith_unimodular_left
#print axioms local_smith_unimodular_right
#print axioms local_smith_integral
#print axioms local_smith_factorization
#print axioms local_smith_off_diag_zero
#print axioms local_smith_div_chain
#print axioms local_smith_diag_div
#print axioms determinant_diag_eq_prod
#print axioms diagProd_nonzero_iff
#print axioms diagProd_val
#print axioms determinant_diag_val
#print axioms local_smith_square_det_eq
#print axioms local_smith_square_nonzero_iff
#print axioms local_smith_square_det_val

end LeanProofs.IPRA.Analysis.RationalLocalSmith
