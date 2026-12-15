import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeIntegralTransfer
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarIdentityDeterminant
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapComposition
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder

/-!
# Rectangular Rational Matrix Algebra and `p`-Local Unimodularity

General-purpose IPRA formalization of rectangular matrix multiplication over
`ℚ`, entrywise matrix equality `matEq`, associativity via the scalar right-map
bridge, determinants of products, `p`-integrality preservation, identity and
diagonal matrices, and `p`-local unimodularity (`unimodular`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell one_mul_canonical)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner
  (qzero subst_qzero qadd subst_qadd qmul subst_qmul canonical subst_canonical canonical_congr
    qmul_canonical qadd_canonical)
open GaussianRationalSyntheticDivision
  (qone subst_qone qone_canonical qzero_canonical qzero_add qadd_congr qmul_congr qmul_zero_left
    qmul_zero_right)
open GaussianReciprocalHorner (qadd_zero_right qmul_one_right qadd_commutative)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalMatrixFiniteSums
  (scalarDot subst_scalarDot matrixProduct subst_matrixProduct product_lookup scalarBody
    scalarData subst_scalarData scalar_body_at scalar_dot_zero scalar_dot_succ)
open RationalRowSpanGaussianEmbedding
  (matrix subst_matrix matrix_lookup combinationAt subst_combinationAt combination_congr
    combination_embedding columnBody)
open RationalGaussianEmbedding
  (scalarZero scalarOne embed subst_embed embed_eq_iff embed_congr embed_equal embed_zero
    embed_one embed_multiply embed_canonical)
open GaussianScalarDeterminant (scalarDet scalarRowEqual scalarCellsEqual subst_scalarCellsEqual
    scalar_det_congr)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant determinant_embedding)
open RationalMatrixProductDeterminant
  (product subst_product product_cell product_cell_embedding determinant_product)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianScalarIdentityDeterminant (identityTable identity_lookup identity_det)
open RationalDeterminantPrimeIntegral
  (integral subst_integral integralRow integralMatrix subst_integralRow subst_integralMatrix
    integral_multiply integral_sum integral_normalize inverseAgreement
    determinant_unit_of_integral_inverse)
open RationalPrimeValuation (nonzero value)
open RationalPrimeValuationOrder (not_dvd_one_of_prime)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_of_eq)
open RationalArithmetic (add multiply negative select subst_select)
open RationalAlgebra (add_congr multiply_congr negative_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem all_shift_var0 {P : Fm PTm (n + 1)} (h : Γ ⊢[PRAAx] .all P) :
    Γ.map Fm.shift ⊢[PRAAx] P := by
  have hs : Γ.map Fm.shift ⊢[PRAAx]
      .all (P.subst (Syn.up (fun i : Fin n => (var i.succ : PTm (n + 1))))) := by
    simpa only [Fm.shift, Syn.shift, Fm.subst_all] using h.shift
  have ha : Γ.map Fm.shift ⊢[PRAAx] P.subst (fun i => Syn.subst (Syn.inst (var 0))
      (Syn.up (fun j : Fin n => (var j.succ : PTm (n + 1))) i)) := by
    simpa only [Syn.inst_zero, Fm.subst_subst] using hs.allE (var 0)
  have hid : (fun i : Fin (n + 1) => Syn.subst (Syn.inst (var 0))
      (Syn.up (fun j : Fin n => (var j.succ : PTm (n + 1))) i)) =
      (var : Fin (n + 1) → PTm (n + 1)) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [Syn.up, Syn.subst_var, Syn.inst]
    | succ j => simp [Syn.up, Syn.shift, Syn.subst_var, Syn.inst]
  rw [hid, Fm.subst_id] at ha
  exact ha

theorem inst2_congr (f : PTm 2) {a a' x x' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] inst2 f a x ≐ inst2 f a' x' := by
  have hl : (fun i : Fin 2 => (![(⟨a, a', ha⟩ : EqPair Γ), ⟨x, x', hx⟩] i).lhs) = ![a, x] := by
    funext i; fin_cases i <;> rfl
  have hr : (fun i : Fin 2 => (![(⟨a, a', ha⟩ : EqPair Γ), ⟨x, x', hx⟩] i).rhs) = ![a', x'] := by
    funext i; fin_cases i <;> rfl
  simpa only [inst2, hl, hr] using
    eqCongrPairs f ![(⟨a, a', ha⟩ : EqPair Γ), ⟨x, x', hx⟩]

theorem cell_congr {A A' i i' j j' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hi : Γ ⊢[PRAAx] i ≐ i') (hj : Γ ⊢[PRAAx] j ≐ j') :
    Γ ⊢[PRAAx] cell A i j ≐ cell A' i' j' := by
  ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [hA, hi, hj] using [subst_cell]

theorem subst_up_shift {m : ℕ} (σ : Fin n → PTm m) (t : PTm n) :
    Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t) := by
  rw [Syn.subst_shift]; simp only [Syn.up_succ, ← Syn.shift_subst]

theorem subst_succ_eq_shift (t : PTm n) :
    Syn.subst (fun i => (var i.succ : PTm (n + 1))) t = Syn.shift t := rfl

/-! ## Section 1: Bit and Branch Helpers -/

def isEq (a b : PTm n) : PTm n := eqb a b
def isLt (a b : PTm n) : PTm n := Algebra.CubeRootTwo.sg (PTm.monus b a)
def condVal (bit tVal fVal : PTm n) : PTm n := select bit fVal tVal

ipra_subst isEq
ipra_subst isLt
ipra_subst condVal [subst_select]

theorem isEq_congr {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] isEq a b ≐ isEq a' b' :=
  AnalyticNumberTheory.Euler.congrEqb ha hb

theorem isEq_cases (a b : PTm n) : Γ ⊢[PRAAx] (isEq a b ≐ zero) ⋎ (isEq a b ≐ one) :=
  Foundations.BoundedReflection.eqb_cases a b

theorem isEq_of_eq {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] isEq a b ≐ one :=
  eqb_of_eq h

theorem eq_of_isEq_one {a b : PTm n} (h : Γ ⊢[PRAAx] isEq a b ≐ one) : Γ ⊢[PRAAx] a ≐ b :=
  Foundations.BoundedReflection.eq_of_eqb h

theorem ne_of_isEq_zero {a b : PTm n} (h : Γ ⊢[PRAAx] isEq a b ≐ zero) :
    Γ ⊢[PRAAx] neg (a ≐ b) :=
  AnalyticNumberTheory.Valuation.ne_of_eqb_zero h

theorem isEq_of_ne {a b : PTm n} (h : Γ ⊢[PRAAx] neg (a ≐ b)) : Γ ⊢[PRAAx] isEq a b ≐ zero := by
  refine .orE (isEq_cases a b) Prf.hyp0 ?_
  exact .botE _ (.impE h.wk (eq_of_isEq_one Prf.hyp0))

theorem isEq_self (a : PTm n) : Γ ⊢[PRAAx] isEq a a ≐ one :=
  isEq_of_eq (.eqRefl a)

theorem isLt_congr {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] isLt a b ≐ isLt a' b' := by
  ipra_congr (isLt (var 0) (var 1) : PTm 2) with [ha, hb]

theorem isLt_of_lt {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) : Γ ⊢[PRAAx] isLt a b ≐ one :=
  AnalyticNumberTheory.Totatives.sg_lt h

theorem isLt_of_le {a b : PTm n} (h : Γ ⊢[PRAAx] le b a) : Γ ⊢[PRAAx] isLt a b ≐ zero :=
  AnalyticNumberTheory.Totatives.sg_le h

theorem isLt_cases (a b : PTm n) : Γ ⊢[PRAAx] (isLt a b ≐ zero) ⋎ (isLt a b ≐ one) :=
  .orE (lt_or_le a b) (.orI₂ (isLt_of_lt Prf.hyp0)) (.orI₁ (isLt_of_le Prf.hyp0))

theorem condVal_congr {bit bit' tVal tVal' fVal fVal' : PTm n}
    (hb : Γ ⊢[PRAAx] bit ≐ bit') (ht : Γ ⊢[PRAAx] tVal ≐ tVal')
    (hf : Γ ⊢[PRAAx] fVal ≐ fVal') :
    Γ ⊢[PRAAx] condVal bit tVal fVal ≐ condVal bit' tVal' fVal' := by
  ipra_congr (condVal (var 0) (var 1) (var 2) : PTm 3) with [hb, ht, hf]

theorem condVal_one {bit tVal fVal : PTm n} (h : Γ ⊢[PRAAx] bit ≐ one) :
    Γ ⊢[PRAAx] condVal bit tVal fVal ≐ tVal :=
  RationalArithmetic.select_one bit fVal tVal h

theorem condVal_zero {bit tVal fVal : PTm n} (h : Γ ⊢[PRAAx] bit ≐ zero) :
    Γ ⊢[PRAAx] condVal bit tVal fVal ≐ fVal :=
  RationalArithmetic.select_zero bit fVal tVal h

/-! ## Section 2: General `GaussianRationalFiniteSum` Helpers -/

theorem wellFormed_QF (c : PTm n) : (RationalNormalForm.wellFormed c).QF := by
  unfold RationalNormalForm.wellFormed
  exact ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩

theorem canonical_QF (q : PTm n) : (canonical q).QF := by
  unfold canonical
  exact ⟨trivial, ⟨wellFormed_QF _, wellFormed_QF _⟩⟩

theorem qsum_congr {t : PTm 2} {N N' x x' : PTm n} (hN : Γ ⊢[PRAAx] N ≐ N')
    (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] sum t N x ≐ sum t N' x' := by
  ipra_congr (sum t (var 0) (var 1) : PTm 2) with [hN, hx] using [subst_sum]

theorem qsum_canonical (t : PTm 2) (N x : PTm n) : Γ ⊢[PRAAx] canonical (sum t N x) := by
  have all : Γ ⊢[PRAAx] .all (canonical (sum t (var 0) (Syn.shift x))) := by
    ipra_qfind (canonical_QF _) [subst_canonical, subst_sum]
    · exact canonical_congr (GaussianRationalFiniteSum.sum_zero t x) qzero_canonical
    · exact canonical_congr (GaussianRationalFiniteSum.sum_succ t (var 0) (Syn.shift x))
        (qadd_canonical _ _)
  simpa only [subst_canonical, subst_sum, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using all.allE N

private def singleTermInv (body : PTm 2) (N c x v k : PTm n) : Fm PTm n :=
  le k N ⟶
    ((lt c k ⟶ sum body k x ≐ v) ⋏ (le k c ⟶ sum body k x ≐ qzero))

ipra_subst singleTermInv [subst_le, subst_lt, subst_sum, subst_qzero]

private theorem singleTermInv_QF (body : PTm 2) (N c x v k : PTm n) :
    (singleTermInv body N c x v k).QF :=
  ⟨le_QF _ _, ⟨⟨lt_QF _ _, trivial⟩, ⟨le_QF _ _, trivial⟩⟩⟩

theorem qsum_single_term (body : PTm 2) (N c x v : PTm n)
    (hc : Γ ⊢[PRAAx] lt c N) (hv : Γ ⊢[PRAAx] canonical v)
    (hit : Γ ⊢[PRAAx] inst2 body c x ≐ v)
    (hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift c) ⟶
      inst2 body (var 0) (Syn.shift x) ≐ qzero)) :
    Γ ⊢[PRAAx] sum body N x ≐ v := by
  let N' := Syn.shift N
  let c' := Syn.shift c
  let x' := Syn.shift x
  let v' := Syn.shift v
  have hvS : Γ.map Fm.shift ⊢[PRAAx] canonical v' := by
    simpa only [v', Fm.shift, subst_canonical, Syn.shift] using hv.shift
  have hitS : Γ.map Fm.shift ⊢[PRAAx] inst2 body c' x' ≐ v' := by
    simpa only [c', x', v', Fm.shift, Fm.subst_eq, subst_inst2, Syn.shift] using hit.shift
  have hzVar : Γ.map Fm.shift ⊢[PRAAx] lt (var 0) N' ⟶ neg (var 0 ≐ c') ⟶
      inst2 body (var 0) x' ≐ qzero := by
    simpa only [N', c', x', Syn.shift] using all_shift_var0 hzero
  have all : Γ ⊢[PRAAx] .all (singleTermInv body N' c' x' v' (var 0)) := by
    ipra_qfind (singleTermInv_QF _ _ _ _ _ _) [N', c', x', v', subst_singleTermInv]
    · refine .impI (.andI ?_ ?_)
      · refine .impI ?_
        exact .botE _ (lt_irrefl zero Fm.bot (lt_of_le_of_lt (zero_le c) Prf.hyp0))
      · refine .impI ?_
        exact GaussianRationalFiniteSum.sum_zero body x
    · refine .impI ?_
      let Δ := le (succ (var 0)) N' :: singleTermInv body N' c' x' v' (var 0) :: Γ.map Fm.shift
      have hkLeN : Δ ⊢[PRAAx] le (succ (var 0)) N' := Prf.hyp0
      have hkLtN : Δ ⊢[PRAAx] lt (var 0) N' := hkLeN
      have ih := Prf.hyp1.impE (le_trans (le_succ_self (var 0)) hkLeN)
      have hzK : Δ ⊢[PRAAx] neg (var 0 ≐ c') ⟶ inst2 body (var 0) x' ≐ qzero :=
        hzVar.wk.wk.impE hkLtN
      have hsumSucc : Δ ⊢[PRAAx] sum body (succ (var 0)) x' ≐
          qadd (sum body (var 0) x') (inst2 body (var 0) x') :=
        GaussianRationalFiniteSum.sum_succ body (var 0) x'
      refine .andI (.impI ?_) (.impI ?_)
      · let Δ₁ := lt c' (succ (var 0)) :: Δ
        refine .orE (lt_or_eq_of_le (Order.le_of_lt_succ (Prf.hyp0 : Δ₁ ⊢[PRAAx] lt c' (succ (var 0))))) ?_ ?_
        · let Δ₂ := lt c' (var 0) :: Δ₁
          have ihSum : Δ₂ ⊢[PRAAx] sum body (var 0) x' ≐ v' := (Prf.andE₁ ih.wk.wk).impE Prf.hyp0
          have hne : Δ₂ ⊢[PRAAx] neg (var 0 ≐ c') :=
            .impI (lt_irrefl c' Fm.bot (lt_congr (.eqRefl c') Prf.hyp0 Prf.hyp1))
          have hterm : Δ₂ ⊢[PRAAx] inst2 body (var 0) x' ≐ qzero := hzK.wk.wk.impE hne
          exact hsumSucc.wk.wk.eqTrans ((qadd_congr ihSum hterm).eqTrans (qadd_zero_right v' hvS.wk.wk.wk.wk))
        · let Δ₂ := (c' ≐ var 0) :: Δ₁
          have hle : Δ₂ ⊢[PRAAx] le (var 0) c' := le_congr (.eqRefl (var 0)) Prf.hyp0.eqSymm (le_refl (var 0))
          have ihZero : Δ₂ ⊢[PRAAx] sum body (var 0) x' ≐ qzero := (Prf.andE₂ ih.wk.wk).impE hle
          have hterm : Δ₂ ⊢[PRAAx] inst2 body (var 0) x' ≐ v' :=
            (inst2_congr body Prf.hyp0.eqSymm (.eqRefl x')).eqTrans hitS.wk.wk.wk.wk
          exact hsumSucc.wk.wk.eqTrans ((qadd_congr ihZero hterm).eqTrans (qzero_add v' hvS.wk.wk.wk.wk))
      · let Δ₁ := le (succ (var 0)) c' :: Δ
        have hkLtC : Δ₁ ⊢[PRAAx] lt (var 0) c' := Prf.hyp0
        have hkLeC : Δ₁ ⊢[PRAAx] le (var 0) c' := le_of_lt hkLtC
        have ihZero : Δ₁ ⊢[PRAAx] sum body (var 0) x' ≐ qzero := (Prf.andE₂ ih.wk).impE hkLeC
        have hne : Δ₁ ⊢[PRAAx] neg (var 0 ≐ c') :=
          .impI (lt_irrefl c' Fm.bot (lt_congr Prf.hyp0 (.eqRefl c') hkLtC.wk))
        have hterm : Δ₁ ⊢[PRAAx] inst2 body (var 0) x' ≐ qzero := hzK.wk.impE hne
        exact hsumSucc.wk.eqTrans ((qadd_congr ihZero hterm).eqTrans (qzero_add qzero qzero_canonical))
  have atN : Γ ⊢[PRAAx] singleTermInv body N c x v N := by
    simpa only [N', c', x', v', subst_singleTermInv, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using all.allE N
  exact (Prf.andE₁ (atN.impE (le_refl N))).impE hc

private def twoTermInv (body : PTm 2) (N a b x va vb k : PTm n) : Fm PTm n :=
  le k N ⟶
    ((lt a k ⋏ lt b k ⟶ sum body k x ≐ qadd va vb) ⋏
      (lt a k ⋏ le k b ⟶ sum body k x ≐ va) ⋏
      (le k a ⋏ lt b k ⟶ sum body k x ≐ vb) ⋏
      (le k a ⋏ le k b ⟶ sum body k x ≐ qzero))

ipra_subst twoTermInv [subst_le, subst_lt, subst_sum, subst_qadd, subst_qzero]

private theorem twoTermInv_QF (body : PTm 2) (N a b x va vb k : PTm n) :
    (twoTermInv body N a b x va vb k).QF :=
  ⟨le_QF _ _,
    ⟨⟨⟨lt_QF _ _, lt_QF _ _⟩, trivial⟩,
      ⟨⟨lt_QF _ _, le_QF _ _⟩, trivial⟩,
      ⟨⟨le_QF _ _, lt_QF _ _⟩, trivial⟩,
      ⟨⟨le_QF _ _, le_QF _ _⟩, trivial⟩⟩⟩

theorem qsum_two_terms (body : PTm 2) (N a b x va vb : PTm n)
    (ha : Γ ⊢[PRAAx] lt a N) (hb : Γ ⊢[PRAAx] lt b N) (hne : Γ ⊢[PRAAx] neg (a ≐ b))
    (hva : Γ ⊢[PRAAx] canonical va) (hvb : Γ ⊢[PRAAx] canonical vb)
    (ha_eq : Γ ⊢[PRAAx] inst2 body a x ≐ va) (hb_eq : Γ ⊢[PRAAx] inst2 body b x ≐ vb)
    (hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift a) ⟶
      neg (var 0 ≐ Syn.shift b) ⟶ inst2 body (var 0) (Syn.shift x) ≐ qzero)) :
    Γ ⊢[PRAAx] sum body N x ≐ qadd va vb := by
  let N' := Syn.shift N
  let a' := Syn.shift a
  let b' := Syn.shift b
  let x' := Syn.shift x
  let va' := Syn.shift va
  let vb' := Syn.shift vb
  have hneS : Γ.map Fm.shift ⊢[PRAAx] neg (a' ≐ b') := by
    simpa only [a', b', Fm.shift, neg, Fm.subst_imp, Fm.subst_eq, Fm.subst_bot, Syn.shift] using hne.shift
  have hvaS : Γ.map Fm.shift ⊢[PRAAx] canonical va' := by
    simpa only [va', Fm.shift, subst_canonical, Syn.shift] using hva.shift
  have hvbS : Γ.map Fm.shift ⊢[PRAAx] canonical vb' := by
    simpa only [vb', Fm.shift, subst_canonical, Syn.shift] using hvb.shift
  have haS : Γ.map Fm.shift ⊢[PRAAx] inst2 body a' x' ≐ va' := by
    simpa only [a', x', va', Fm.shift, Fm.subst_eq, subst_inst2, Syn.shift] using ha_eq.shift
  have hbS : Γ.map Fm.shift ⊢[PRAAx] inst2 body b' x' ≐ vb' := by
    simpa only [b', x', vb', Fm.shift, Fm.subst_eq, subst_inst2, Syn.shift] using hb_eq.shift
  have hzVar : Γ.map Fm.shift ⊢[PRAAx] lt (var 0) N' ⟶ neg (var 0 ≐ a') ⟶
      neg (var 0 ≐ b') ⟶ inst2 body (var 0) x' ≐ qzero := by
    simpa only [N', a', b', x', Syn.shift] using all_shift_var0 hzero
  have all : Γ ⊢[PRAAx] .all (twoTermInv body N' a' b' x' va' vb' (var 0)) := by
    ipra_qfind (twoTermInv_QF _ _ _ _ _ _ _ _) [N', a', b', x', va', vb', subst_twoTermInv]
    · refine .impI (.andI (.impI ?_) (.andI (.impI ?_) (.andI (.impI ?_) (.impI ?_))))
      · exact .botE _ (lt_irrefl zero Fm.bot (lt_of_le_of_lt (zero_le a) (Prf.andE₁ Prf.hyp0)))
      · exact .botE _ (lt_irrefl zero Fm.bot (lt_of_le_of_lt (zero_le a) (Prf.andE₁ Prf.hyp0)))
      · exact .botE _ (lt_irrefl zero Fm.bot (lt_of_le_of_lt (zero_le b) (Prf.andE₂ Prf.hyp0)))
      · exact GaussianRationalFiniteSum.sum_zero body x
    · refine .impI ?_
      let Δ := le (succ (var 0)) N' :: twoTermInv body N' a' b' x' va' vb' (var 0) :: Γ.map Fm.shift
      have hkLtN : Δ ⊢[PRAAx] lt (var 0) N' := Prf.hyp0
      have ih := Prf.hyp1.impE (le_trans (le_succ_self (var 0)) (Prf.hyp0 : Δ ⊢[PRAAx] le (succ (var 0)) N'))
      have hzK : Δ ⊢[PRAAx] neg (var 0 ≐ a') ⟶ neg (var 0 ≐ b') ⟶ inst2 body (var 0) x' ≐ qzero :=
        hzVar.wk.wk.impE hkLtN
      have hsumSucc : Δ ⊢[PRAAx] sum body (succ (var 0)) x' ≐
          qadd (sum body (var 0) x') (inst2 body (var 0) x') :=
        GaussianRationalFiniteSum.sum_succ body (var 0) x'
      have ihAB : Δ ⊢[PRAAx] lt a' (var 0) ⋏ lt b' (var 0) ⟶ sum body (var 0) x' ≐ qadd va' vb' := .andE₁ ih
      have ihA : Δ ⊢[PRAAx] lt a' (var 0) ⋏ le (var 0) b' ⟶ sum body (var 0) x' ≐ va' := .andE₁ (.andE₂ ih)
      have ihB : Δ ⊢[PRAAx] le (var 0) a' ⋏ lt b' (var 0) ⟶ sum body (var 0) x' ≐ vb' := .andE₁ (.andE₂ (.andE₂ ih))
      have ihZ : Δ ⊢[PRAAx] le (var 0) a' ⋏ le (var 0) b' ⟶ sum body (var 0) x' ≐ qzero := .andE₂ (.andE₂ (.andE₂ ih))
      refine .andI (.impI ?_) (.andI (.impI ?_) (.andI (.impI ?_) (.impI ?_)))
      · let Δ₁ := (lt a' (succ (var 0)) ⋏ lt b' (succ (var 0))) :: Δ
        refine .orE (lt_or_eq_of_le (Order.le_of_lt_succ (.andE₁ (Prf.hyp0 : Δ₁ ⊢[PRAAx] _)))) ?_ ?_
        · let Δ₂ := lt a' (var 0) :: Δ₁
          refine .orE (lt_or_eq_of_le (Order.le_of_lt_succ (.andE₂ (Prf.hyp1 : Δ₂ ⊢[PRAAx] _)))) ?_ ?_
          · let Δ₃ := lt b' (var 0) :: Δ₂
            have hS : Δ₃ ⊢[PRAAx] sum body (var 0) x' ≐ qadd va' vb' :=
              ihAB.wk.wk.wk.impE (.andI Prf.hyp1 Prf.hyp0)
            have hna : Δ₃ ⊢[PRAAx] neg (var 0 ≐ a') :=
              .impI (lt_irrefl a' Fm.bot (lt_congr (.eqRefl a') Prf.hyp0 Prf.hyp1.wk))
            have hnb : Δ₃ ⊢[PRAAx] neg (var 0 ≐ b') :=
              .impI (lt_irrefl b' Fm.bot (lt_congr (.eqRefl b') Prf.hyp0 Prf.hyp1))
            have ht : Δ₃ ⊢[PRAAx] inst2 body (var 0) x' ≐ qzero := (hzK.wk.wk.wk.impE hna).impE hnb
            exact hsumSucc.wk.wk.wk.eqTrans ((qadd_congr hS ht).eqTrans (qadd_zero_right _ (qadd_canonical _ _)))
          · let Δ₃ := (b' ≐ var 0) :: Δ₂
            have hS : Δ₃ ⊢[PRAAx] sum body (var 0) x' ≐ va' :=
              ihA.wk.wk.wk.impE (.andI Prf.hyp1 (le_congr (.eqRefl _) Prf.hyp0.eqSymm (le_refl _)))
            have ht : Δ₃ ⊢[PRAAx] inst2 body (var 0) x' ≐ vb' :=
              (inst2_congr body Prf.hyp0.eqSymm (.eqRefl x')).eqTrans hbS.wk.wk.wk.wk.wk
            exact hsumSucc.wk.wk.wk.eqTrans (qadd_congr hS ht)
        · let Δ₂ := (a' ≐ var 0) :: Δ₁
          refine .orE (lt_or_eq_of_le (Order.le_of_lt_succ (.andE₂ (Prf.hyp1 : Δ₂ ⊢[PRAAx] _)))) ?_ ?_
          · let Δ₃ := lt b' (var 0) :: Δ₂
            have hS : Δ₃ ⊢[PRAAx] sum body (var 0) x' ≐ vb' :=
              ihB.wk.wk.wk.impE (.andI (le_congr (.eqRefl _) Prf.hyp1.eqSymm (le_refl _)) Prf.hyp0)
            have ht : Δ₃ ⊢[PRAAx] inst2 body (var 0) x' ≐ va' :=
              (inst2_congr body Prf.hyp1.eqSymm (.eqRefl x')).eqTrans haS.wk.wk.wk.wk.wk
            exact hsumSucc.wk.wk.wk.eqTrans ((qadd_congr hS ht).eqTrans (qadd_commutative vb' va'))
          · let Δ₃ := (b' ≐ var 0) :: Δ₂
            exact .botE _ (.impE hneS.wk.wk.wk.wk.wk (Prf.hyp1.eqTrans Prf.hyp0.eqSymm))
      · let Δ₁ := (lt a' (succ (var 0)) ⋏ le (succ (var 0)) b') :: Δ
        have hkb : Δ₁ ⊢[PRAAx] lt (var 0) b' := .andE₂ Prf.hyp0
        have hnb : Δ₁ ⊢[PRAAx] neg (var 0 ≐ b') :=
          .impI (lt_irrefl b' Fm.bot (lt_congr Prf.hyp0 (.eqRefl b') hkb.wk))
        refine .orE (lt_or_eq_of_le (Order.le_of_lt_succ (.andE₁ (Prf.hyp0 : Δ₁ ⊢[PRAAx] _)))) ?_ ?_
        · let Δ₂ := lt a' (var 0) :: Δ₁
          have hS : Δ₂ ⊢[PRAAx] sum body (var 0) x' ≐ va' :=
            ihA.wk.wk.impE (.andI Prf.hyp0 (le_of_lt hkb.wk))
          have hna : Δ₂ ⊢[PRAAx] neg (var 0 ≐ a') :=
            .impI (lt_irrefl a' Fm.bot (lt_congr (.eqRefl a') Prf.hyp0 Prf.hyp1))
          have ht : Δ₂ ⊢[PRAAx] inst2 body (var 0) x' ≐ qzero := (hzK.wk.wk.impE hna).impE hnb.wk
          exact hsumSucc.wk.wk.eqTrans ((qadd_congr hS ht).eqTrans (qadd_zero_right va' hvaS.wk.wk.wk.wk))
        · let Δ₂ := (a' ≐ var 0) :: Δ₁
          have hS : Δ₂ ⊢[PRAAx] sum body (var 0) x' ≐ qzero :=
            ihZ.wk.wk.impE (.andI (le_congr (.eqRefl _) Prf.hyp0.eqSymm (le_refl _)) (le_of_lt hkb.wk))
          have ht : Δ₂ ⊢[PRAAx] inst2 body (var 0) x' ≐ va' :=
            (inst2_congr body Prf.hyp0.eqSymm (.eqRefl x')).eqTrans haS.wk.wk.wk.wk
          exact hsumSucc.wk.wk.eqTrans ((qadd_congr hS ht).eqTrans (qzero_add va' hvaS.wk.wk.wk.wk))
      · let Δ₁ := (le (succ (var 0)) a' ⋏ lt b' (succ (var 0))) :: Δ
        have hka : Δ₁ ⊢[PRAAx] lt (var 0) a' := .andE₁ Prf.hyp0
        have hna : Δ₁ ⊢[PRAAx] neg (var 0 ≐ a') :=
          .impI (lt_irrefl a' Fm.bot (lt_congr Prf.hyp0 (.eqRefl a') hka.wk))
        refine .orE (lt_or_eq_of_le (Order.le_of_lt_succ (.andE₂ (Prf.hyp0 : Δ₁ ⊢[PRAAx] _)))) ?_ ?_
        · let Δ₂ := lt b' (var 0) :: Δ₁
          have hS : Δ₂ ⊢[PRAAx] sum body (var 0) x' ≐ vb' :=
            ihB.wk.wk.impE (.andI (le_of_lt hka.wk) Prf.hyp0)
          have hnb : Δ₂ ⊢[PRAAx] neg (var 0 ≐ b') :=
            .impI (lt_irrefl b' Fm.bot (lt_congr (.eqRefl b') Prf.hyp0 Prf.hyp1))
          have ht : Δ₂ ⊢[PRAAx] inst2 body (var 0) x' ≐ qzero := (hzK.wk.wk.impE hna.wk).impE hnb
          exact hsumSucc.wk.wk.eqTrans ((qadd_congr hS ht).eqTrans (qadd_zero_right vb' hvbS.wk.wk.wk.wk))
        · let Δ₂ := (b' ≐ var 0) :: Δ₁
          have hS : Δ₂ ⊢[PRAAx] sum body (var 0) x' ≐ qzero :=
            ihZ.wk.wk.impE (.andI (le_of_lt hka.wk) (le_congr (.eqRefl _) Prf.hyp0.eqSymm (le_refl _)))
          have ht : Δ₂ ⊢[PRAAx] inst2 body (var 0) x' ≐ vb' :=
            (inst2_congr body Prf.hyp0.eqSymm (.eqRefl x')).eqTrans hbS.wk.wk.wk.wk
          exact hsumSucc.wk.wk.eqTrans ((qadd_congr hS ht).eqTrans (qzero_add vb' hvbS.wk.wk.wk.wk))
      · let Δ₁ := (le (succ (var 0)) a' ⋏ le (succ (var 0)) b') :: Δ
        have hka : Δ₁ ⊢[PRAAx] lt (var 0) a' := .andE₁ Prf.hyp0
        have hkb : Δ₁ ⊢[PRAAx] lt (var 0) b' := .andE₂ Prf.hyp0
        have hS : Δ₁ ⊢[PRAAx] sum body (var 0) x' ≐ qzero :=
          ihZ.wk.impE (.andI (le_of_lt hka) (le_of_lt hkb))
        have hna : Δ₁ ⊢[PRAAx] neg (var 0 ≐ a') :=
          .impI (lt_irrefl a' Fm.bot (lt_congr Prf.hyp0 (.eqRefl a') hka.wk))
        have hnb : Δ₁ ⊢[PRAAx] neg (var 0 ≐ b') :=
          .impI (lt_irrefl b' Fm.bot (lt_congr Prf.hyp0 (.eqRefl b') hkb.wk))
        have ht : Δ₁ ⊢[PRAAx] inst2 body (var 0) x' ≐ qzero := (hzK.wk.impE hna).impE hnb
        exact hsumSucc.wk.eqTrans ((qadd_congr hS ht).eqTrans (qzero_add qzero qzero_canonical))
  have atN : Γ ⊢[PRAAx] twoTermInv body N a b x va vb N := by
    simpa only [N', a', b', x', va', vb', subst_twoTermInv, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using all.allE N
  exact (Prf.andE₁ (atN.impE (le_refl N))).impE (.andI ha hb)

def addShiftBody (f : PTm 2) : PTm 2 := inst2 f (fstT (var 1) + var 0) (sndT (var 1))

theorem addShiftBody_at (f : PTm 2) (m i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (addShiftBody f) i (pairT m x) ≐ inst2 f (m + i) x := by
  have hsub : (fun k : Fin 2 => Syn.subst ![i, pairT m x] (![fstT (var 1) + var 0, sndT (var 1)] k)) =
      ![fstT (pairT m x) + i, sndT (pairT m x)] := by
    funext k
    fin_cases k <;> simp [subst_fstT, subst_sndT, PTm.subst_add, Syn.subst_var]
  have heq : inst2 (addShiftBody f) i (pairT m x) =
      inst2 f (fstT (pairT m x) + i) (sndT (pairT m x)) := by
    simp only [addShiftBody, inst2, Syn.subst_subst, hsub]
  rw [heq]
  exact inst2_congr f (congrAdd (fst_pair m x) (.eqRefl i)) (snd_pair m x)

theorem qsum_split (f : PTm 2) (m k x : PTm n) :
    Γ ⊢[PRAAx] sum f (m + k) x ≐ qadd (sum f m x) (sum (addShiftBody f) k (pairT m x)) := by
  let m' := Syn.shift m
  let x' := Syn.shift x
  have all : Γ ⊢[PRAAx] .all (sum f (m' + var 0) x' ≐
      qadd (sum f m' x') (sum (addShiftBody f) (var 0) (pairT m' x'))) := by
    ipra_qfind (True.intro) [m', x', subst_sum, subst_qadd, subst_pairT, PTm.subst_add]
    · have lhs : Γ ⊢[PRAAx] sum f (m + zero) x ≐ sum f m x :=
        qsum_congr (add_zero m) (.eqRefl x)
      have rhs : Γ ⊢[PRAAx]
          qadd (sum f m x) (sum (addShiftBody f) zero (pairT m x)) ≐ sum f m x :=
        (qadd_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_zero (addShiftBody f) (pairT m x))).eqTrans
          (qadd_zero_right _ (qsum_canonical f m x))
      exact lhs.eqTrans rhs.eqSymm
    · have hstepSucc : ((sum f (m' + var 0) x' ≐
          qadd (sum f m' x') (sum (addShiftBody f) (var 0) (pairT m' x'))) :: Γ.map Fm.shift) ⊢[PRAAx]
          sum f (m' + succ (var 0)) x' ≐ qadd (sum f (m' + var 0) x') (inst2 f (m' + var 0) x') :=
        (qsum_congr (add_succ m' (var 0)) (.eqRefl x')).eqTrans
          (GaussianRationalFiniteSum.sum_succ f (m' + var 0) x')
      have hterm : ((sum f (m' + var 0) x' ≐
          qadd (sum f m' x') (sum (addShiftBody f) (var 0) (pairT m' x'))) :: Γ.map Fm.shift) ⊢[PRAAx]
          inst2 f (m' + var 0) x' ≐ inst2 (addShiftBody f) (var 0) (pairT m' x') :=
        (addShiftBody_at f m' (var 0) x').eqSymm
      have hcombine := hstepSucc.eqTrans ((qadd_congr Prf.hyp0 hterm).eqTrans
        (qadd_associative (sum f m' x') (sum (addShiftBody f) (var 0) (pairT m' x'))
          (inst2 (addShiftBody f) (var 0) (pairT m' x'))))
      exact hcombine.eqTrans (qadd_congr (.eqRefl _)
        (GaussianRationalFiniteSum.sum_succ (addShiftBody f) (var 0) (pairT m' x')).eqSymm)
  simpa only [m', x', Fm.subst_eq, subst_sum, subst_qadd, subst_pairT, PTm.subst_add,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE k

/-! ## Section 3: Rectangular Matrix Product and Matrix Equality -/

private def matMulBody : PTm 3 :=
  combinationAt (fstT (sndT (var 2))) (sndT (sndT (var 2))) (entry (fstT (var 2)) (var 0)) (var 1)

def matMul (A B M N K : PTm n) : PTm n := table matMulBody M K (pairT A (pairT B N))

ipra_subst matMul [subst_table, subst_pairT]

theorem matMul_congr {A A' B B' M M' N N' K K' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B')
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N') (hK : Γ ⊢[PRAAx] K ≐ K') :
    Γ ⊢[PRAAx] matMul A B M N K ≐ matMul A' B' M' N' K' := by
  ipra_congr (matMul (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with [hA, hB, hM, hN, hK]

theorem matMul_cell (A B M N K i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] cell (matMul A B M N K) i j ≐ combinationAt B N (entry A i) j := by
  refine (table_lookup matMulBody M K (pairT A (pairT B N)) i j hi hj).eqTrans ?_
  simp only [matMulBody, inst3, subst_combinationAt, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact combination_congr (snd_pair _ _).fstE (snd_pair _ _).sndE
    (Foundations.SequenceComposition.entry_congr (fst_pair _ _) (.eqRefl _)) (.eqRefl _)

theorem matMul_cell_embedding (A B M N K i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] embed (cell (matMul A B M N K) i j) ≐
      scalarDot (matrix A M N) (matrix B N K) N i j := by
  refine (embed_congr (matMul_cell A B M N K i j hi hj)).eqTrans
    ((combination_embedding B N K (entry A i) j hj).eqTrans ?_)
  apply GaussianRationalFiniteSum.sum_congr_bounded GaussianRationalRowSpan.columnBody scalarBody N
    (GaussianRationalRowSpan.columnData (matrix B N K)
      (RationalPolynomialGaussianEmbedding.coefficients (entry A i) N) j)
    (scalarData (matrix A M N) (matrix B N K) i j)
  ipra_enter [hk]
  let A' := Syn.shift A
  let B' := Syn.shift B
  let M' := Syn.shift M
  let N' := Syn.shift N
  let K' := Syn.shift K
  let i' := Syn.shift i
  let j' := Syn.shift j
  let k : PTm (n + 1) := var 0
  let Δ := lt k N' :: Γ.map Fm.shift
  have hi' : Δ ⊢[PRAAx] lt i' M' := (Order.shift_lt hi).wk
  have es := (RationalPolynomialGaussianEmbedding.coefficient_lookup (Γ := Δ)
    (entry A' i') N' k hk).eqTrans (matrix_lookup A' M' N' i' k hi' hk).eqSymm
  have left := (GaussianRationalRowSpan.column_body_at (matrix B' N' K')
    (RationalPolynomialGaussianEmbedding.coefficients (entry A' i') N') j' k).eqTrans
    (qmul_congr es (.eqRefl _))
  have right := scalar_body_at (Γ := Δ) (matrix A' M' N') (matrix B' N' K') i' j' k
  simpa only [Δ, A', B', M', N', K', i', j', k, Syn.shift,
    GaussianRationalRowSpan.subst_columnData, subst_scalarData, subst_matrix,
    RationalPolynomialGaussianEmbedding.subst_coefficients, subst_entry, subst_inst2] using
    left.eqTrans right.eqSymm

theorem matMul_cell_rightMap (A B M N K i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] embed (cell (matMul A B M N K) i j) ≐
      cell (rightMap (matrix A M N) (matrix B N K) M N K) i j :=
  (matMul_cell_embedding A B M N K i j hi hj).eqTrans
    (right_map_cell (matrix A M N) (matrix B N K) M N K i j hi hj).eqSymm

def matEqRow (A B N i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    rationalEq (cell (Syn.shift A) (Syn.shift i) (var 0))
      (cell (Syn.shift B) (Syn.shift i) (var 0)))

def matEq (A B M N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶ matEqRow (Syn.shift A) (Syn.shift B) (Syn.shift N) (var 0))

ipra_subst matEqRow [Syn.subst_shift, Syn.shift_subst]
ipra_subst matEq [Syn.subst_shift, Syn.shift_subst]

theorem matEq_at {A B M N i j : PTm n} (h : Γ ⊢[PRAAx] matEq A B M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell A i j) (cell B i j) := by
  have row : Γ ⊢[PRAAx] matEqRow A B N i := by
    ipra_elim h at i with [hi] using [matEq]
  ipra_elim row at j with [hj] using [matEqRow]

theorem matEq_intro (A B M N : PTm n)
    (h : (lt (var 0) (Syn.shift (Syn.shift N)) :: lt (var 1) (Syn.shift (Syn.shift M)) ::
      Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx]
      rationalEq (cell (Syn.shift (Syn.shift A)) (var 1) (var 0))
        (cell (Syn.shift (Syn.shift B)) (var 1) (var 0))) :
    Γ ⊢[PRAAx] matEq A B M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq]
  exact h

theorem matEq_refl (A M N : PTm n) : Γ ⊢[PRAAx] matEq A A M N :=
  matEq_intro A A M N (rationalEq_refl _)

theorem matEq_symm {A B M N : PTm n} (h : Γ ⊢[PRAAx] matEq A B M N) :
    Γ ⊢[PRAAx] matEq B A M N := by
  refine matEq_intro B A M N ?_
  have hs : (lt (var 0) (Syn.shift (Syn.shift N)) :: lt (var 1) (Syn.shift (Syn.shift M)) ::
      Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx]
      matEq (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift B)) (Syn.shift (Syn.shift M))
        (Syn.shift (Syn.shift N)) := by
    simpa only [Fm.shift, Function.comp_apply, List.map_map, subst_matEq, Syn.shift] using h.shift.shift.wk.wk
  exact rationalEq_symm (matEq_at hs Prf.hyp1 Prf.hyp0)

theorem matEq_trans {A B C M N : PTm n} (h₁ : Γ ⊢[PRAAx] matEq A B M N)
    (h₂ : Γ ⊢[PRAAx] matEq B C M N) : Γ ⊢[PRAAx] matEq A C M N := by
  refine matEq_intro A C M N ?_
  let Δ := lt (var 0) (Syn.shift (Syn.shift N)) :: lt (var 1) (Syn.shift (Syn.shift M)) ::
    Γ.map (Fm.shift ∘ Fm.shift)
  have hs₁ : Δ ⊢[PRAAx] matEq (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift B))
      (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift N)) := by
    simpa only [Δ, Fm.shift, Function.comp_apply, List.map_map, subst_matEq, Syn.shift] using h₁.shift.shift.wk.wk
  have hs₂ : Δ ⊢[PRAAx] matEq (Syn.shift (Syn.shift B)) (Syn.shift (Syn.shift C))
      (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift N)) := by
    simpa only [Δ, Fm.shift, Function.comp_apply, List.map_map, subst_matEq, Syn.shift] using h₂.shift.shift.wk.wk
  exact rationalEq_trans (matEq_at hs₁ Prf.hyp1 Prf.hyp0) (matEq_at hs₂ Prf.hyp1 Prf.hyp0)

theorem matEq_of_eq {A B M N : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) : Γ ⊢[PRAAx] matEq A B M N :=
  matEq_intro A B M N (rationalEq_of_eq (cell_congr
    (by simpa only [Fm.shift, Function.comp_apply, List.map_map, Fm.subst_eq, Syn.shift] using h.shift.shift.wk.wk)
    (.eqRefl _) (.eqRefl _)))

theorem matEq_congr {A A' B B' M M' N N' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B')
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N')
    (h : Γ ⊢[PRAAx] matEq A B M N) : Γ ⊢[PRAAx] matEq A' B' M' N' := by
  ipra_eqSubsts (matEq (var 0) (var 1) (var 2) (var 3) : Fm PTm 4) with [hA, hB, hM, hN] from h
    using [subst_matEq]

theorem matMul_square_cell (A B m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matMul A B m m m) i j ≐ cell (product A B m) i j :=
  (matMul_cell A B m m m i j hi hj).eqTrans (product_cell A B m i j hi hj).eqSymm

theorem matEq_matMul_product (A B m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A B m m m) (product A B m) m m := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matMul, subst_product]
  exact rationalEq_of_eq (matMul_square_cell _ _ _ (var 1) (var 0) Prf.hyp1 Prf.hyp0)

theorem scalar_dot_congr_cells (A A' B B' N i j : PTm n)
    (hA : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      cell (Syn.shift A) (Syn.shift i) (var 0) ≐ cell (Syn.shift A') (Syn.shift i) (var 0)))
    (hB : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      cell (Syn.shift B) (var 0) (Syn.shift j) ≐ cell (Syn.shift B') (var 0) (Syn.shift j))) :
    Γ ⊢[PRAAx] scalarDot A B N i j ≐ scalarDot A' B' N i j := by
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded scalarBody scalarBody N
    (scalarData A B i j) (scalarData A' B' i j) ?_
  ipra_enter [hk]
  let A₁ := Syn.shift A
  let A₁' := Syn.shift A'
  let B₁ := Syn.shift B
  let B₁' := Syn.shift B'
  let N₁ := Syn.shift N
  let i₁ := Syn.shift i
  let j₁ := Syn.shift j
  let k : PTm (n + 1) := var 0
  let Δ := lt k N₁ :: Γ.map Fm.shift
  have hAk : Δ ⊢[PRAAx] cell A₁ i₁ k ≐ cell A₁' i₁ k :=
    (all_shift_var0 hA).wk.impE hk
  have hBk : Δ ⊢[PRAAx] cell B₁ k j₁ ≐ cell B₁' k j₁ :=
    (all_shift_var0 hB).wk.impE hk
  have e := (scalar_body_at (Γ := Δ) A₁ B₁ i₁ j₁ k).eqTrans
    ((qmul_congr hAk hBk).eqTrans (scalar_body_at (Γ := Δ) A₁' B₁' i₁ j₁ k).eqSymm)
  simpa only [Δ, A₁, A₁', B₁, B₁', N₁, i₁, j₁, k, Syn.shift, subst_scalarData] using e

private theorem matEq_embed_cells {A B M N : PTm n} (h : Γ ⊢[PRAAx] matEq A B M N)
    (i : PTm n) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      cell (Syn.shift (matrix A M N)) (Syn.shift i) (var 0) ≐
      cell (Syn.shift (matrix B M N)) (Syn.shift i) (var 0)) := by
  ipra_enter [hk] with [h' := h, hi' := hi] using [subst_matEq, subst_matrix, subst_cell]
  let A' := Syn.shift A
  let B' := Syn.shift B
  let M' := Syn.shift M
  let N' := Syn.shift N
  let i' := Syn.shift i
  let k : PTm (n + 1) := var 0
  exact (matrix_lookup A' M' N' i' k hi' hk).eqTrans
    ((embed_equal _ _ (matEq_at h' hi' hk)).eqTrans (matrix_lookup B' M' N' i' k hi' hk).eqSymm)

private theorem matEq_embed_cols {A B M N : PTm n} (h : Γ ⊢[PRAAx] matEq A B M N)
    (j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      cell (Syn.shift (matrix A M N)) (var 0) (Syn.shift j) ≐
      cell (Syn.shift (matrix B M N)) (var 0) (Syn.shift j)) := by
  ipra_enter [hk] with [h' := h, hj' := hj] using [subst_matEq, subst_matrix, subst_cell]
  let A' := Syn.shift A
  let B' := Syn.shift B
  let M' := Syn.shift M
  let N' := Syn.shift N
  let j' := Syn.shift j
  let k : PTm (n + 1) := var 0
  exact (matrix_lookup A' M' N' k j' hk hj').eqTrans
    ((embed_equal _ _ (matEq_at h' hk hj')).eqTrans (matrix_lookup B' M' N' k j' hk hj').eqSymm)

theorem matMul_congr_left {A A' : PTm n} (B M N K : PTm n)
    (h : Γ ⊢[PRAAx] matEq A A' M N) :
    Γ ⊢[PRAAx] matEq (matMul A B M N K) (matMul A' B M N K) M K := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matMul]
  let A₂ := Syn.shift (Syn.shift A)
  let A₂' := Syn.shift (Syn.shift A')
  let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let K₂ := Syn.shift (Syn.shift K)
  let Δ := lt (var 0) K₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have h₂ : Δ ⊢[PRAAx] matEq A₂ A₂' M₂ N₂ := by
    simpa only [Δ, A₂, A₂', M₂, N₂, Fm.shift, Function.comp_apply, List.map_map, subst_matEq, Syn.shift] using
      h.shift.shift.wk.wk
  have hi : Δ ⊢[PRAAx] lt (var 1) M₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) K₂ := Prf.hyp0
  have hAcells := matEq_embed_cells h₂ (var 1) hi
  have hBrefl : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₂) ⟶
      cell (Syn.shift (matrix B₂ N₂ K₂)) (var 0) (Syn.shift (var 0)) ≐
      cell (Syn.shift (matrix B₂ N₂ K₂)) (var 0) (Syn.shift (var 0))) := by
    ipra_enter [_hk]
    exact .eqRefl _
  have dotEq := scalar_dot_congr_cells (matrix A₂ M₂ N₂) (matrix A₂' M₂ N₂)
    (matrix B₂ N₂ K₂) (matrix B₂ N₂ K₂) N₂ (var 1) (var 0) hAcells hBrefl
  have embEq := (matMul_cell_embedding A₂ B₂ M₂ N₂ K₂ (var 1) (var 0) hi hj).eqTrans
    (dotEq.eqTrans (matMul_cell_embedding A₂' B₂ M₂ N₂ K₂ (var 1) (var 0) hi hj).eqSymm)
  exact (embed_eq_iff _ _).iffMp embEq

theorem matMul_congr_right (A : PTm n) {B B' : PTm n} (M N K : PTm n)
    (h : Γ ⊢[PRAAx] matEq B B' N K) :
    Γ ⊢[PRAAx] matEq (matMul A B M N K) (matMul A B' M N K) M K := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matMul]
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let B₂' := Syn.shift (Syn.shift B')
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let K₂ := Syn.shift (Syn.shift K)
  let Δ := lt (var 0) K₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have h₂ : Δ ⊢[PRAAx] matEq B₂ B₂' N₂ K₂ := by
    simpa only [Δ, B₂, B₂', N₂, K₂, Fm.shift, Function.comp_apply, List.map_map, subst_matEq, Syn.shift] using
      h.shift.shift.wk.wk
  have hi : Δ ⊢[PRAAx] lt (var 1) M₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) K₂ := Prf.hyp0
  have hArefl : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₂) ⟶
      cell (Syn.shift (matrix A₂ M₂ N₂)) (Syn.shift (var 1)) (var 0) ≐
      cell (Syn.shift (matrix A₂ M₂ N₂)) (Syn.shift (var 1)) (var 0)) := by
    ipra_enter [_hk]
    exact .eqRefl _
  have hBcols := matEq_embed_cols h₂ (var 0) hj
  have dotEq := scalar_dot_congr_cells (matrix A₂ M₂ N₂) (matrix A₂ M₂ N₂)
    (matrix B₂ N₂ K₂) (matrix B₂' N₂ K₂) N₂ (var 1) (var 0) hArefl hBcols
  have embEq := (matMul_cell_embedding A₂ B₂ M₂ N₂ K₂ (var 1) (var 0) hi hj).eqTrans
    (dotEq.eqTrans (matMul_cell_embedding A₂ B₂' M₂ N₂ K₂ (var 1) (var 0) hi hj).eqSymm)
  exact (embed_eq_iff _ _).iffMp embEq

theorem matMul_assoc (A B C M N K L : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matMul A B M N K) C M K L) (matMul A (matMul B C N K L) M N L) M L := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matMul]
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let C₂ := Syn.shift (Syn.shift C)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let K₂ := Syn.shift (Syn.shift K)
  let L₂ := Syn.shift (Syn.shift L)
  let Δ := lt (var 0) L₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt (var 1) M₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) L₂ := Prf.hyp0
  have hAB : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K₂) ⟶
      cell (Syn.shift (matrix (matMul A₂ B₂ M₂ N₂ K₂) M₂ K₂)) (Syn.shift (var 1)) (var 0) ≐
      cell (Syn.shift (rightMap (matrix A₂ M₂ N₂) (matrix B₂ N₂ K₂) M₂ N₂ K₂))
        (Syn.shift (var 1)) (var 0)) := by
    ipra_enter [hk] with [hi' := hi] using [subst_matrix, subst_matMul, subst_rightMap, subst_cell]
    exact (matrix_lookup _ _ _ _ _ hi' hk).eqTrans
      (matMul_cell_rightMap _ _ _ _ _ _ _ hi' hk)
  have hCrefl : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K₂) ⟶
      cell (Syn.shift (matrix C₂ K₂ L₂)) (var 0) (Syn.shift (var 0)) ≐
      cell (Syn.shift (matrix C₂ K₂ L₂)) (var 0) (Syn.shift (var 0))) := by
    ipra_enter [_hk]
    exact .eqRefl _
  have hL : Δ ⊢[PRAAx] embed (cell (matMul (matMul A₂ B₂ M₂ N₂ K₂) C₂ M₂ K₂ L₂) (var 1) (var 0)) ≐
      cell (rightMap (rightMap (matrix A₂ M₂ N₂) (matrix B₂ N₂ K₂) M₂ N₂ K₂) (matrix C₂ K₂ L₂) M₂ K₂ L₂)
        (var 1) (var 0) :=
    (matMul_cell_embedding _ _ _ _ _ _ _ hi hj).eqTrans
      ((scalar_dot_congr_cells _ _ _ _ K₂ (var 1) (var 0) hAB hCrefl).eqTrans
        (right_map_cell _ _ M₂ K₂ L₂ (var 1) (var 0) hi hj).eqSymm)
  have hArefl : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₂) ⟶
      cell (Syn.shift (matrix A₂ M₂ N₂)) (Syn.shift (var 1)) (var 0) ≐
      cell (Syn.shift (matrix A₂ M₂ N₂)) (Syn.shift (var 1)) (var 0)) := by
    ipra_enter [_hk]
    exact .eqRefl _
  have hBC : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₂) ⟶
      cell (Syn.shift (matrix (matMul B₂ C₂ N₂ K₂ L₂) N₂ L₂)) (var 0) (Syn.shift (var 0)) ≐
      cell (Syn.shift (rightMap (matrix B₂ N₂ K₂) (matrix C₂ K₂ L₂) N₂ K₂ L₂))
        (var 0) (Syn.shift (var 0))) := by
    ipra_enter [hk] with [hj' := hj] using [subst_matrix, subst_matMul, subst_rightMap, subst_cell]
    exact (matrix_lookup _ _ _ _ _ hk hj').eqTrans
      (matMul_cell_rightMap _ _ _ _ _ _ _ hk hj')
  have hR : Δ ⊢[PRAAx] embed (cell (matMul A₂ (matMul B₂ C₂ N₂ K₂ L₂) M₂ N₂ L₂) (var 1) (var 0)) ≐
      cell (rightMap (matrix A₂ M₂ N₂) (rightMap (matrix B₂ N₂ K₂) (matrix C₂ K₂ L₂) N₂ K₂ L₂) M₂ N₂ L₂)
        (var 1) (var 0) :=
    (matMul_cell_embedding _ _ _ _ _ _ _ hi hj).eqTrans
      ((scalar_dot_congr_cells _ _ _ _ N₂ (var 1) (var 0) hArefl hBC).eqTrans
        (right_map_cell _ _ M₂ N₂ L₂ (var 1) (var 0) hi hj).eqSymm)
  exact (embed_eq_iff _ _).iffMp (hL.eqTrans
    ((right_map_assoc_at (matrix A₂ M₂ N₂) (matrix B₂ N₂ K₂) (matrix C₂ K₂ L₂)
      M₂ N₂ K₂ L₂ (var 1) (var 0) hi hj).eqTrans hR.eqSymm))

/-! ## Section 4: Determinants and `p`-Integrality -/

theorem scalarCellsEqual_of_matEq (A B m : PTm n) (h : Γ ⊢[PRAAx] matEq A B m m) :
    Γ ⊢[PRAAx] scalarCellsEqual (matrix A m m) (matrix B m m) m := by
  refine .allI (.impI (.allI (.impI ?_)))
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let m₂ := Syn.shift (Syn.shift m)
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  let E := lt (var 0) m₂ :: Δ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
  have hi' : E ⊢[PRAAx] lt (var 1) m₂ := by
    simpa only [E, m₂, Syn.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one] using
      (Order.shift_lt hi).wk
  have hj : E ⊢[PRAAx] lt (var 0) m₂ := Prf.hyp0
  have h₂ : E ⊢[PRAAx] matEq A₂ B₂ m₂ m₂ := by
    simpa only [E, Δ, List.map_cons, A₂, B₂, m₂, Fm.shift, subst_matEq, Syn.shift] using
      h.shift.shift.wk.wk
  have eqv := (matrix_lookup A₂ m₂ m₂ (var 1) (var 0) hi' hj).eqTrans
    ((embed_equal _ _ (matEq_at h₂ hi' hj)).eqTrans
      (matrix_lookup B₂ m₂ m₂ (var 1) (var 0) hi' hj).eqSymm)
  simpa only [E, Δ, List.map_cons, A₂, B₂, m₂, Syn.shift, subst_matrix, subst_cell,
    Fin.succ_zero_eq_one, Syn.subst_var] using
    GaussianRationalValueEquality.equal_values_of_recode_equal _ _
      (GaussianTranslatedNonconstant.recode_congr eqv)

theorem determinant_congr {A A' m m' : PTm n} (hA : Γ ⊢[PRAAx] A ≐ A')
    (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] determinant A m ≐ determinant A' m' := by
  ipra_congr (determinant (var 0) (var 1) : PTm 2) with [hA, hm] using [subst_determinant]

theorem determinant_congr_matEq (A B m : PTm n) (h : Γ ⊢[PRAAx] matEq A B m m) :
    Γ ⊢[PRAAx] rationalEq (determinant A m) (determinant B m) :=
  (embed_eq_iff _ _).iffMp ((determinant_embedding A m).eqTrans
    ((scalar_det_congr _ _ m (scalarCellsEqual_of_matEq A B m h)).eqTrans
      (determinant_embedding B m).eqSymm))

theorem determinant_matMul (A B m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (matMul A B m m m) m)
      (multiply (determinant A m) (determinant B m)) :=
  rationalEq_trans (determinant_congr_matEq (matMul A B m m m) (product A B m) m
    (matEq_matMul_product A B m)) (determinant_product A B m)

theorem wellFormed_congr {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y)
    (hy : Γ ⊢[PRAAx] RationalNormalForm.wellFormed y) :
    Γ ⊢[PRAAx] RationalNormalForm.wellFormed x := by
  ipra_eqSubsts (RationalNormalForm.wellFormed (var 0) : Fm PTm 1) with [h.eqSymm] from hy
    using [RationalNormalForm.subst_wellFormed]

theorem wellFormed_scalarZero : Γ ⊢[PRAAx] RationalNormalForm.wellFormed (scalarZero : PTm n) :=
  RationalNormalForm.normalize_well_formed _ one (le_refl one)

theorem wellFormed_scalarOne : Γ ⊢[PRAAx] RationalNormalForm.wellFormed (scalarOne : PTm n) :=
  RationalNormalForm.normalize_well_formed _ one (le_refl one)

theorem denominatorOf_congr {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] RationalSupMetric.denominatorOf x ≐ RationalSupMetric.denominatorOf y := by
  ipra_congr (RationalSupMetric.denominatorOf (var 0) : PTm 1) with [h]
    using [RationalSupMetric.subst_denominatorOf]

theorem integral_congr {p p' x y : PTm n} (hp : Γ ⊢[PRAAx] p ≐ p')
    (hx : Γ ⊢[PRAAx] x ≐ y) (hi : Γ ⊢[PRAAx] integral p x) :
    Γ ⊢[PRAAx] integral p' y := by
  ipra_eqSubsts (integral (var 0) (var 1) : Fm PTm 2) with [hp, hx] from hi using [subst_integral]

theorem integral_zero (p : PTm n) (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p) :
    Γ ⊢[PRAAx] integral p scalarZero :=
  integral_normalize p one (ZT.ofNat zero) hp (le_refl one) (not_dvd_one_of_prime hp)

theorem integral_one (p : PTm n) (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p) :
    Γ ⊢[PRAAx] integral p scalarOne :=
  integral_normalize p one (ZT.ofNat one) hp (le_refl one) (not_dvd_one_of_prime hp)

theorem integral_of_rationalEq {p x y : PTm n}
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hx : Γ ⊢[PRAAx] RationalNormalForm.wellFormed x)
    (hxy : Γ ⊢[PRAAx] rationalEq x y) (hy : Γ ⊢[PRAAx] integral p y) :
    Γ ⊢[PRAAx] integral p x :=
  RationalPrimeIntegralTransfer.integral_of_equal p x y hp hx hxy hy

def wellFormedRow (A N i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    RationalNormalForm.wellFormed (cell (Syn.shift A) (Syn.shift i) (var 0)))

def wellFormedRect (A M N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶ wellFormedRow (Syn.shift A) (Syn.shift N) (var 0))

ipra_subst wellFormedRow [Syn.subst_shift, Syn.shift_subst]
ipra_subst wellFormedRect [Syn.subst_shift, Syn.shift_subst]

theorem wellFormedRect_at {A M N i j : PTm n} (h : Γ ⊢[PRAAx] wellFormedRect A M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] RationalNormalForm.wellFormed (cell A i j) := by
  have row : Γ ⊢[PRAAx] wellFormedRow A N i := by
    ipra_elim h at i with [hi] using [wellFormedRect]
  ipra_elim row at j with [hj] using [wellFormedRow]

theorem wellFormedRect_intro (A M N : PTm n)
    (h : (lt (var 0) (Syn.shift (Syn.shift N)) :: lt (var 1) (Syn.shift (Syn.shift M)) ::
      Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx]
      RationalNormalForm.wellFormed (cell (Syn.shift (Syn.shift A)) (var 1) (var 0))) :
    Γ ⊢[PRAAx] wellFormedRect A M N := by
  unfold wellFormedRect wellFormedRow
  ipra_enter [hi, hj] using [subst_cell, RationalNormalForm.subst_wellFormed]
  exact h

theorem wellFormedRect_matMul (A B M N K : PTm n) :
    Γ ⊢[PRAAx] wellFormedRect (matMul A B M N K) M K := by
  refine wellFormedRect_intro _ _ _ ?_
  simp only [Syn.shift, subst_matMul]
  exact wellFormed_congr (matMul_cell _ _ _ _ _ (var 1) (var 0) Prf.hyp1 Prf.hyp0)
    (RationalFiniteSum.sum_well_formed columnBody _ _)

def integralRectRow (p A N i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    integral (Syn.shift p) (cell (Syn.shift A) (Syn.shift i) (var 0)))

def integralRect (p A M N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶
    integralRectRow (Syn.shift p) (Syn.shift A) (Syn.shift N) (var 0))

ipra_subst integralRectRow [Syn.subst_shift, Syn.shift_subst]
ipra_subst integralRect [Syn.subst_shift, Syn.shift_subst]

theorem integralRect_at {p A M N i j : PTm n} (h : Γ ⊢[PRAAx] integralRect p A M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] integral p (cell A i j) := by
  have row : Γ ⊢[PRAAx] integralRectRow p A N i := by
    ipra_elim h at i with [hi] using [integralRect]
  ipra_elim row at j with [hj] using [integralRectRow]

theorem integralRect_intro (p A M N : PTm n)
    (h : (lt (var 0) (Syn.shift (Syn.shift N)) :: lt (var 1) (Syn.shift (Syn.shift M)) ::
      Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx]
      integral (Syn.shift (Syn.shift p)) (cell (Syn.shift (Syn.shift A)) (var 1) (var 0))) :
    Γ ⊢[PRAAx] integralRect p A M N := by
  unfold integralRect integralRectRow
  ipra_enter [hi, hj] using [subst_integral, subst_cell]
  exact h

theorem integralRect_congr {p p' A A' M M' N N' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hA : Γ ⊢[PRAAx] A ≐ A')
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N')
    (h : Γ ⊢[PRAAx] integralRect p A M N) :
    Γ ⊢[PRAAx] integralRect p' A' M' N' := by
  ipra_eqSubsts (integralRect (var 0) (var 1) (var 2) (var 3) : Fm PTm 4) with [hp, hA, hM, hN] from h
    using [subst_integralRect]

theorem integralRect_congr_matEq (p A B M N : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hw : Γ ⊢[PRAAx] wellFormedRect A M N)
    (heq : Γ ⊢[PRAAx] matEq A B M N)
    (hB : Γ ⊢[PRAAx] integralRect p B M N) :
    Γ ⊢[PRAAx] integralRect p A M N := by
  refine integralRect_intro p A M N ?_
  let p₂ := Syn.shift (Syn.shift p)
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, Function.comp_apply, List.map_map, AnalyticNumberTheory.Fermat.subst_prime,
      Syn.shift] using hp.shift.shift.wk.wk
  have hw₂ : Δ ⊢[PRAAx] wellFormedRect A₂ M₂ N₂ := by
    simpa only [Δ, A₂, M₂, N₂, Fm.shift, Function.comp_apply, List.map_map, subst_wellFormedRect,
      Syn.shift] using hw.shift.shift.wk.wk
  have heq₂ : Δ ⊢[PRAAx] matEq A₂ B₂ M₂ N₂ := by
    simpa only [Δ, A₂, B₂, M₂, N₂, Fm.shift, Function.comp_apply, List.map_map, subst_matEq, Syn.shift] using
      heq.shift.shift.wk.wk
  have hB₂ : Δ ⊢[PRAAx] integralRect p₂ B₂ M₂ N₂ := by
    simpa only [Δ, p₂, B₂, M₂, N₂, Fm.shift, Function.comp_apply, List.map_map, subst_integralRect,
      Syn.shift] using hB.shift.shift.wk.wk
  exact integral_of_rationalEq hp₂ (wellFormedRect_at hw₂ Prf.hyp1 Prf.hyp0)
    (matEq_at heq₂ Prf.hyp1 Prf.hyp0) (integralRect_at hB₂ Prf.hyp1 Prf.hyp0)

theorem integralMatrix_of_integralRect {p A m : PTm n} (h : Γ ⊢[PRAAx] integralRect p A m m) :
    Γ ⊢[PRAAx] integralMatrix p A m := by
  unfold integralMatrix integralRow
  ipra_enter [hi, hj] with [h' := h] using [subst_integralRect, subst_integral, subst_cell]
  exact integralRect_at h' hi hj

theorem integralRect_of_integralMatrix {p A m : PTm n} (h : Γ ⊢[PRAAx] integralMatrix p A m) :
    Γ ⊢[PRAAx] integralRect p A m m := by
  refine integralRect_intro p A m m ?_
  let p₂ := Syn.shift (Syn.shift p)
  let A₂ := Syn.shift (Syn.shift A)
  let m₂ := Syn.shift (Syn.shift m)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hm : Δ ⊢[PRAAx] integralMatrix p₂ A₂ m₂ := by
    simpa only [Δ, p₂, A₂, m₂, Fm.shift, Function.comp_apply, List.map_map, subst_integralMatrix,
      Syn.shift] using h.shift.shift.wk.wk
  have row : Δ ⊢[PRAAx] integralRow p₂ A₂ m₂ (var 1) := by
    ipra_elim hm at (var 1) with [Prf.hyp1] using [integralMatrix, subst_integralRow]
  ipra_elim row at (var 0) with [Prf.hyp0] using [integralRow, subst_integral, subst_cell]

theorem integralRect_matMul (p A B M N K : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A M N) (hB : Γ ⊢[PRAAx] integralRect p B N K) :
    Γ ⊢[PRAAx] integralRect p (matMul A B M N K) M K := by
  refine integralRect_intro p (matMul A B M N K) M K ?_
  simp only [Syn.shift, subst_matMul]
  let p₂ := Syn.shift (Syn.shift p)
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let K₂ := Syn.shift (Syn.shift K)
  let Δ := lt (var 0) K₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, Function.comp_apply, List.map_map, AnalyticNumberTheory.Fermat.subst_prime,
      Syn.shift] using hp.shift.shift.wk.wk
  have hA₂ : Δ ⊢[PRAAx] integralRect p₂ A₂ M₂ N₂ := by
    simpa only [Δ, p₂, A₂, M₂, N₂, Fm.shift, Function.comp_apply, List.map_map, subst_integralRect,
      Syn.shift] using hA.shift.shift.wk.wk
  have hB₂ : Δ ⊢[PRAAx] integralRect p₂ B₂ N₂ K₂ := by
    simpa only [Δ, p₂, B₂, N₂, K₂, Fm.shift, Function.comp_apply, List.map_map, subst_integralRect,
      Syn.shift] using hB.shift.shift.wk.wk
  have hsum : Δ ⊢[PRAAx] integral p₂ (combinationAt B₂ N₂ (entry A₂ (var 1)) (var 0)) := by
    unfold combinationAt
    refine integral_sum columnBody p₂ (GaussianRationalRowSpan.columnData B₂ (entry A₂ (var 1)) (var 0)) N₂ hp₂ ?_
    unfold RationalDeterminantPrimeIntegral.integralTerms
    ipra_enter [hk] with [hA' := hA₂, hB' := hB₂] using
      [AnalyticNumberTheory.Fermat.subst_prime, subst_integral,
        GaussianRationalRowSpan.subst_columnData, subst_entry]
    let k : PTm (n + 3) := var 0
    let A₃ := Syn.shift A₂
    let B₃ := Syn.shift B₂
    let M₃ := Syn.shift M₂
    let N₃ := Syn.shift N₂
    let K₃ := Syn.shift K₂
    let p₃ := Syn.shift p₂
    let i₃ := Syn.shift (var 1 : PTm (n + 2))
    let j₃ := Syn.shift (var 0 : PTm (n + 2))
    let Δ' := lt k N₃ :: Δ.map Fm.shift
    have hp₃ : Δ' ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p₃ := by
      simpa only [Δ', p₃, Fm.shift, AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp₂.shift.wk
    have hi₃ : Δ' ⊢[PRAAx] lt i₃ M₃ := by
      simpa only [Δ', i₃, M₃, Fm.shift, subst_lt, Syn.shift] using
        (Prf.hyp1 : Δ ⊢[PRAAx] lt (var 1) M₂).shift.wk
    have hj₃ : Δ' ⊢[PRAAx] lt j₃ K₃ := by
      simpa only [Δ', j₃, K₃, Fm.shift, subst_lt, Syn.shift] using
        (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) K₂).shift.wk
    have ha : Δ' ⊢[PRAAx] integral p₃ (cell A₃ i₃ k) := integralRect_at hA' hi₃ hk
    have hb : Δ' ⊢[PRAAx] integral p₃ (cell B₃ k j₃) := integralRect_at hB' hk hj₃
    have hmul : Δ' ⊢[PRAAx] integral p₃ (multiply (cell A₃ i₃ k) (cell B₃ k j₃)) :=
      integral_multiply p₃ _ _ hp₃ ha hb
    have hterm : Δ' ⊢[PRAAx] RationalFiniteSum.term columnBody k
        (GaussianRationalRowSpan.columnData B₃ (entry A₃ i₃) j₃) ≐
        multiply (cell A₃ i₃ k) (cell B₃ k j₃) := by
      simpa only [cell, entry] using
        RationalRowSpanGaussianEmbedding.column_body_at (Γ := Δ') B₃ (entry A₃ i₃) j₃ k
    exact integral_congr (.eqRefl p₃) hterm.eqSymm hmul
  exact integral_congr (.eqRefl p₂) (matMul_cell A₂ B₂ M₂ N₂ K₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqSymm hsum

/-! ## Section 5: Identity and Diagonal Matrices -/

private def identityBody : PTm 3 := condVal (isEq (var 0) (var 1)) scalarOne scalarZero

def identityMat (m : PTm n) : PTm n := table identityBody m m zero

ipra_subst identityMat [subst_table]

theorem identityMat_at (m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (identityMat m) i j ≐ condVal (isEq i j) scalarOne scalarZero := by
  refine (table_lookup identityBody m m zero i j hi hj).eqTrans ?_
  simp only [identityBody, inst3, subst_condVal, subst_isEq,
    RationalGaussianEmbedding.subst_scalarOne, RationalGaussianEmbedding.subst_scalarZero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact .eqRefl _

theorem identityMat_diag (m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (he : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] cell (identityMat m) i j ≐ scalarOne :=
  (identityMat_at m i j hi hj).eqTrans (condVal_one (isEq_of_eq he))

theorem identityMat_off (m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] cell (identityMat m) i j ≐ scalarZero :=
  (identityMat_at m i j hi hj).eqTrans (condVal_zero (isEq_of_ne hne))

theorem integralRect_identityMat (p m : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p) :
    Γ ⊢[PRAAx] integralRect p (identityMat m) m m := by
  refine integralRect_intro p (identityMat m) m m ?_
  simp only [Syn.shift, subst_identityMat]
  let p₂ := Syn.shift (Syn.shift p)
  let m₂ := Syn.shift (Syn.shift m)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, Function.comp_apply, List.map_map, AnalyticNumberTheory.Fermat.subst_prime,
      Syn.shift] using hp.shift.shift.wk.wk
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · exact integral_congr (.eqRefl p₂) (identityMat_diag m₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqSymm
      (integral_one p₂ hp₂.wk)
  · exact integral_congr (.eqRefl p₂) (identityMat_off m₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqSymm
      (integral_zero p₂ hp₂.wk)

theorem wellFormedRect_identityMat (m : PTm n) :
    Γ ⊢[PRAAx] wellFormedRect (identityMat m) m m := by
  refine wellFormedRect_intro (identityMat m) m m ?_
  simp only [Syn.shift, subst_identityMat]
  let m₂ := Syn.shift (Syn.shift m)
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · exact wellFormed_congr (identityMat_diag m₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0) wellFormed_scalarOne
  · exact wellFormed_congr (identityMat_off m₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0) wellFormed_scalarZero

theorem matMul_id_left (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (identityMat M) A M M N) A M N := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matMul, subst_identityMat]
  let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt (var 1) M₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) N₂ := Prf.hyp0
  have hit : Δ ⊢[PRAAx] inst2 scalarBody (var 1)
      (scalarData (matrix (identityMat M₂) M₂ M₂) (matrix A₂ M₂ N₂) (var 1) (var 0)) ≐
      embed (cell A₂ (var 1) (var 0)) := by
    have hbody := scalar_body_at (Γ := Δ) (matrix (identityMat M₂) M₂ M₂) (matrix A₂ M₂ N₂) (var 1) (var 0) (var 1)
    have hI := (matrix_lookup (identityMat M₂) M₂ M₂ (var 1) (var 1) hi hi).eqTrans
      ((embed_congr (identityMat_diag M₂ (var 1) (var 1) hi hi (.eqRefl _))).eqTrans embed_one)
    have hA := matrix_lookup A₂ M₂ N₂ (var 1) (var 0) hi hj
    exact hbody.eqTrans ((qmul_congr hI hA).eqTrans (one_mul_canonical _ (embed_canonical _)))
  have hzero : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M₂) ⟶ neg (var 0 ≐ Syn.shift (var 1)) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix (identityMat M₂) M₂ M₂) (matrix A₂ M₂ N₂) (var 1) (var 0))) ≐ qzero) := by
    ipra_enter [hk]
    refine .impI ?_
    let A₃ := Syn.shift A₂
    let M₃ := Syn.shift M₂
    let N₃ := Syn.shift N₂
    let k : PTm (n + 3) := var 0
    let i₃ : PTm (n + 3) := var 2
    let j₃ : PTm (n + 3) := var 1
    let Δ' := neg (k ≐ i₃) :: lt k M₃ :: Δ.map Fm.shift
    have hi₃ : Δ' ⊢[PRAAx] lt i₃ M₃ := by
      simpa only [Δ', i₃, M₃, Fm.shift, subst_lt, Syn.shift, Syn.subst_var,
        Fin.succ_one_eq_two] using hi.shift.wk.wk
    have hk₃ : Δ' ⊢[PRAAx] lt k M₃ := Prf.hyp1
    have hne : Δ' ⊢[PRAAx] neg (i₃ ≐ k) :=
      .impI (.impE (Prf.hyp0 : Δ' ⊢[PRAAx] neg (k ≐ i₃)).wk Prf.hyp0.eqSymm)
    have hI : Δ' ⊢[PRAAx] cell (matrix (identityMat M₃) M₃ M₃) i₃ k ≐ qzero :=
      (matrix_lookup (identityMat M₃) M₃ M₃ i₃ k hi₃ hk₃).eqTrans
        ((embed_congr (identityMat_off M₃ i₃ k hi₃ hk₃ hne)).eqTrans embed_zero)
    have hbody := scalar_body_at (Γ := Δ') (matrix (identityMat M₃) M₃ M₃) (matrix A₃ M₃ N₃) i₃ j₃ k
    exact hbody.eqTrans ((qmul_congr hI (.eqRefl _)).eqTrans (qmul_zero_left _))
  have hsum : Δ ⊢[PRAAx] scalarDot (matrix (identityMat M₂) M₂ M₂) (matrix A₂ M₂ N₂) M₂ (var 1) (var 0) ≐
      embed (cell A₂ (var 1) (var 0)) :=
    qsum_single_term scalarBody M₂ (var 1)
      (scalarData (matrix (identityMat M₂) M₂ M₂) (matrix A₂ M₂ N₂) (var 1) (var 0))
      (embed (cell A₂ (var 1) (var 0))) hi (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp ((matMul_cell_embedding (identityMat M₂) A₂ M₂ M₂ N₂ (var 1) (var 0) hi hj).eqTrans hsum)

theorem matMul_id_right (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A (identityMat N) M N N) A M N := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matMul, subst_identityMat]
  let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt (var 1) M₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) N₂ := Prf.hyp0
  have hit : Δ ⊢[PRAAx] inst2 scalarBody (var 0)
      (scalarData (matrix A₂ M₂ N₂) (matrix (identityMat N₂) N₂ N₂) (var 1) (var 0)) ≐
      embed (cell A₂ (var 1) (var 0)) := by
    have hbody := scalar_body_at (Γ := Δ) (matrix A₂ M₂ N₂) (matrix (identityMat N₂) N₂ N₂) (var 1) (var 0) (var 0)
    have hA := matrix_lookup A₂ M₂ N₂ (var 1) (var 0) hi hj
    have hI := (matrix_lookup (identityMat N₂) N₂ N₂ (var 0) (var 0) hj hj).eqTrans
      ((embed_congr (identityMat_diag N₂ (var 0) (var 0) hj hj (.eqRefl _))).eqTrans embed_one)
    exact hbody.eqTrans ((qmul_congr hA hI).eqTrans (qmul_one_right _ (embed_canonical _)))
  have hzero : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₂) ⟶ neg (var 0 ≐ Syn.shift (var 0)) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix A₂ M₂ N₂) (matrix (identityMat N₂) N₂ N₂) (var 1) (var 0))) ≐ qzero) := by
    ipra_enter [hk]
    refine .impI ?_
    let A₃ := Syn.shift A₂
    let M₃ := Syn.shift M₂
    let N₃ := Syn.shift N₂
    let k : PTm (n + 3) := var 0
    let i₃ : PTm (n + 3) := var 2
    let j₃ : PTm (n + 3) := var 1
    let Δ' := neg (k ≐ j₃) :: lt k N₃ :: Δ.map Fm.shift
    have hj₃ : Δ' ⊢[PRAAx] lt j₃ N₃ := by
      simpa only [Δ', j₃, N₃, Fm.shift, subst_lt, Syn.shift, Syn.subst_var,
        Fin.succ_zero_eq_one] using hj.shift.wk.wk
    have hk₃ : Δ' ⊢[PRAAx] lt k N₃ := Prf.hyp1
    have hI : Δ' ⊢[PRAAx] cell (matrix (identityMat N₃) N₃ N₃) k j₃ ≐ qzero :=
      (matrix_lookup (identityMat N₃) N₃ N₃ k j₃ hk₃ hj₃).eqTrans
        ((embed_congr (identityMat_off N₃ k j₃ hk₃ hj₃ Prf.hyp0)).eqTrans embed_zero)
    have hbody := scalar_body_at (Γ := Δ') (matrix A₃ M₃ N₃) (matrix (identityMat N₃) N₃ N₃) i₃ j₃ k
    exact hbody.eqTrans ((qmul_congr (.eqRefl _) hI).eqTrans (qmul_zero_right _))
  have hsum : Δ ⊢[PRAAx] scalarDot (matrix A₂ M₂ N₂) (matrix (identityMat N₂) N₂ N₂) N₂ (var 1) (var 0) ≐
      embed (cell A₂ (var 1) (var 0)) :=
    qsum_single_term scalarBody N₂ (var 0)
      (scalarData (matrix A₂ M₂ N₂) (matrix (identityMat N₂) N₂ N₂) (var 1) (var 0))
      (embed (cell A₂ (var 1) (var 0))) hj (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp ((matMul_cell_embedding A₂ (identityMat N₂) M₂ N₂ N₂ (var 1) (var 0) hi hj).eqTrans hsum)

theorem determinant_identityMat (m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (identityMat m) m) scalarOne := by
  have hcells : Γ ⊢[PRAAx] scalarCellsEqual (matrix (identityMat m) m m) (identityTable m) m := by
    refine .allI (.impI (.allI (.impI ?_)))
    let m₂ := Syn.shift (Syn.shift m)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let E := lt (var 0) m₂ :: Δ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
    have hi' : E ⊢[PRAAx] lt (var 1) m₂ := by
      simpa only [E, m₂, Syn.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one] using
        (Order.shift_lt hi).wk
    have hj : E ⊢[PRAAx] lt (var 0) m₂ := Prf.hyp0
    have e : E ⊢[PRAAx] cell (matrix (identityMat m₂) m₂ m₂) (var 1) (var 0) ≐
        cell (identityTable m₂) (var 1) (var 0) := by
      refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
      · have hL := (matrix_lookup (identityMat m₂) m₂ m₂ (var 1) (var 0) hi'.wk hj.wk).eqTrans
          ((embed_congr (identityMat_diag m₂ (var 1) (var 0) hi'.wk hj.wk Prf.hyp0)).eqTrans embed_one)
        have hR := (identity_lookup m₂ (var 1) (var 0) hi'.wk hj.wk).eqTrans
          (GaussianRationalLagrangeCardinals.delta_equal (var 1) (var 0) Prf.hyp0)
        exact hL.eqTrans hR.eqSymm
      · have hL := (matrix_lookup (identityMat m₂) m₂ m₂ (var 1) (var 0) hi'.wk hj.wk).eqTrans
          ((embed_congr (identityMat_off m₂ (var 1) (var 0) hi'.wk hj.wk Prf.hyp0)).eqTrans embed_zero)
        have hR := (identity_lookup m₂ (var 1) (var 0) hi'.wk hj.wk).eqTrans
          (GaussianRationalLagrangeCardinals.delta_unequal (var 1) (var 0) Prf.hyp0)
        exact hL.eqTrans hR.eqSymm
    simpa only [E, Δ, List.map_cons, m₂, Syn.shift, subst_matrix, subst_identityMat,
      GaussianScalarIdentityDeterminant.subst_identityTable, subst_cell,
      Fin.succ_zero_eq_one, Syn.subst_var] using
      GaussianRationalValueEquality.equal_values_of_recode_equal _ _
        (GaussianTranslatedNonconstant.recode_congr e)
  exact (embed_eq_iff _ _).iffMp ((determinant_embedding (identityMat m) m).eqTrans
    ((scalar_det_congr _ _ m hcells).eqTrans ((identity_det m).eqTrans embed_one.eqSymm)))

theorem determinant_conj_inv (P Q X m : PTm n)
    (hPQ : Γ ⊢[PRAAx] matEq (matMul P Q m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] rationalEq (determinant (matMul (matMul P X m m m) Q m m m) m) (determinant X m) := by
  have h1 := determinant_matMul (Γ := Γ) (matMul P X m m m) Q m
  have hProd : Γ ⊢[PRAAx] embed (determinant (matMul (matMul P X m m m) Q m m m) m) ≐
      qmul (qmul (embed (determinant P m)) (embed (determinant X m))) (embed (determinant Q m)) :=
    ((embed_equal _ _ h1).eqTrans (embed_multiply _ _)).eqTrans
      (qmul_congr ((embed_equal _ _ (determinant_matMul P X m)).eqTrans (embed_multiply _ _)) (.eqRefl _))
  have hPQdet : Γ ⊢[PRAAx] qmul (embed (determinant P m)) (embed (determinant Q m)) ≐ qone :=
    (embed_multiply _ _).eqSymm.eqTrans
      ((embed_equal _ _ (rationalEq_trans (rationalEq_symm (determinant_matMul P Q m))
        (rationalEq_trans (determinant_congr_matEq (matMul P Q m m m) (identityMat m) m hPQ)
          (determinant_identityMat m)))).eqTrans embed_one)
  let dp := embed (determinant P m)
  let dx := embed (determinant X m)
  let dq := embed (determinant Q m)
  have hAssoc : Γ ⊢[PRAAx] qmul (qmul dp dx) dq ≐ qmul dx (qmul dp dq) :=
    (qmul_congr (GaussianRationalPowerAlgebra.qmul_commutative dp dx) (.eqRefl dq)).eqTrans
      (GaussianReciprocalHorner.qmul_associative dx dp dq)
  have hStep : Γ ⊢[PRAAx] qmul dx (qmul dp dq) ≐ dx :=
    (qmul_congr (.eqRefl dx) hPQdet).eqTrans (qmul_one_right dx (embed_canonical _))
  exact (embed_eq_iff _ _).iffMp (hProd.eqTrans (hAssoc.eqTrans hStep))

private def diagBody : PTm 3 := condVal (isEq (var 0) (var 1)) (entry (var 2) (var 0)) scalarZero

def diagMat (m d : PTm n) : PTm n := table diagBody m m d

ipra_subst diagMat [subst_table]

theorem diagMat_at (m d i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (diagMat m d) i j ≐ condVal (isEq i j) (entry d i) scalarZero := by
  refine (table_lookup diagBody m m d i j hi hj).eqTrans ?_
  simp only [diagBody, inst3, subst_condVal, subst_isEq, subst_entry,
    RationalGaussianEmbedding.subst_scalarZero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact .eqRefl _

theorem diagMat_diag (m d i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (he : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] cell (diagMat m d) i j ≐ entry d i :=
  (diagMat_at m d i j hi hj).eqTrans (condVal_one (isEq_of_eq he))

theorem diagMat_off (m d i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] cell (diagMat m d) i j ≐ scalarZero :=
  (diagMat_at m d i j hi hj).eqTrans (condVal_zero (isEq_of_ne hne))

theorem integralRect_diagMat (p m d : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hd : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      integral (Syn.shift p) (entry (Syn.shift d) (var 0)))) :
    Γ ⊢[PRAAx] integralRect p (diagMat m d) m m := by
  refine integralRect_intro p (diagMat m d) m m ?_
  simp only [Syn.shift, subst_diagMat]
  let p₂ := Syn.shift (Syn.shift p)
  let m₂ := Syn.shift (Syn.shift m)
  let d₂ := Syn.shift (Syn.shift d)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, Function.comp_apply, List.map_map, AnalyticNumberTheory.Fermat.subst_prime,
      Syn.shift] using hp.shift.shift.wk.wk
  have hd₂ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₂) ⟶
      integral (Syn.shift p₂) (entry (Syn.shift d₂) (var 0))) := by
    simpa only [Δ, p₂, m₂, d₂, Fm.shift, Function.comp_apply, List.map_map, Fm.subst_all, Fm.subst_imp,
      subst_lt, subst_integral, subst_entry, Syn.subst_var, Syn.up_zero, subst_up_shift,
      subst_succ_eq_shift] using hd.shift.shift.wk.wk
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · have hit : ((var 1 ≐ var 0) :: Δ) ⊢[PRAAx] integral p₂ (entry d₂ (var 1)) := by
      have ru : Δ ⊢[PRAAx] lt (var 1) m₂ ⟶ integral p₂ (entry d₂ (var 1)) := by
        simpa only [Fm.subst_imp, subst_lt, subst_integral, subst_entry, Syn.subst_var, Syn.inst_zero,
          Syn.subst_inst_shift] using hd₂.allE (var 1)
      exact (ru.impE Prf.hyp1).wk
    exact integral_congr (.eqRefl p₂) (diagMat_diag m₂ d₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqSymm hit
  · exact integral_congr (.eqRefl p₂) (diagMat_off m₂ d₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqSymm
      (integral_zero p₂ hp₂.wk)

theorem matMul_diag_left (d A M N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (diagMat M d) A M M N) i j) (multiply (entry d i) (cell A i j)) := by
  have hit : Γ ⊢[PRAAx] inst2 scalarBody i
      (scalarData (matrix (diagMat M d) M M) (matrix A M N) i j) ≐
      embed (multiply (entry d i) (cell A i j)) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix (diagMat M d) M M) (matrix A M N) i j i
    have hD := (matrix_lookup (diagMat M d) M M i i hi hi).eqTrans
      (embed_congr (diagMat_diag M d i i hi hi (.eqRefl _)))
    have hA := matrix_lookup A M N i j hi hj
    exact hbody.eqTrans ((qmul_congr hD hA).eqTrans (embed_multiply (entry d i) (cell A i j)).eqSymm)
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶ neg (var 0 ≐ Syn.shift i) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix (diagMat M d) M M) (matrix A M N) i j)) ≐ qzero) := by
    ipra_enter [hk]
    refine .impI ?_
    let d₁ := Syn.shift d
    let A₁ := Syn.shift A
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let i₁ := Syn.shift i
    let j₁ := Syn.shift j
    let k : PTm (n + 1) := var 0
    let Δ := neg (k ≐ i₁) :: lt k M₁ :: Γ.map Fm.shift
    have hi₁ : Δ ⊢[PRAAx] lt i₁ M₁ := by
      simpa only [Δ, i₁, M₁, Fm.shift, subst_lt, Syn.shift] using hi.shift.wk.wk
    have hk₁ : Δ ⊢[PRAAx] lt k M₁ := Prf.hyp1
    have hne : Δ ⊢[PRAAx] neg (i₁ ≐ k) :=
      .impI (.impE (Prf.hyp0 : Δ ⊢[PRAAx] neg (k ≐ i₁)).wk Prf.hyp0.eqSymm)
    have hD : Δ ⊢[PRAAx] cell (matrix (diagMat M₁ d₁) M₁ M₁) i₁ k ≐ qzero :=
      (matrix_lookup (diagMat M₁ d₁) M₁ M₁ i₁ k hi₁ hk₁).eqTrans
        ((embed_congr (diagMat_off M₁ d₁ i₁ k hi₁ hk₁ hne)).eqTrans embed_zero)
    have hbody := scalar_body_at (Γ := Δ) (matrix (diagMat M₁ d₁) M₁ M₁) (matrix A₁ M₁ N₁) i₁ j₁ k
    simpa only [Δ, d₁, A₁, M₁, N₁, i₁, j₁, k, Syn.shift] using
      hbody.eqTrans ((qmul_congr hD (.eqRefl _)).eqTrans (qmul_zero_left _))
  have hsum : Γ ⊢[PRAAx] scalarDot (matrix (diagMat M d) M M) (matrix A M N) M i j ≐
      embed (multiply (entry d i) (cell A i j)) :=
    qsum_single_term scalarBody M i
      (scalarData (matrix (diagMat M d) M M) (matrix A M N) i j)
      (embed (multiply (entry d i) (cell A i j))) hi (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp ((matMul_cell_embedding (diagMat M d) A M M N i j hi hj).eqTrans hsum)

theorem matMul_diag_right (A d M N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (diagMat N d) M N N) i j) (multiply (cell A i j) (entry d j)) := by
  have hit : Γ ⊢[PRAAx] inst2 scalarBody j
      (scalarData (matrix A M N) (matrix (diagMat N d) N N) i j) ≐
      embed (multiply (cell A i j) (entry d j)) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix A M N) (matrix (diagMat N d) N N) i j j
    have hA := matrix_lookup A M N i j hi hj
    have hD := (matrix_lookup (diagMat N d) N N j j hj hj).eqTrans
      (embed_congr (diagMat_diag N d j j hj hj (.eqRefl _)))
    exact hbody.eqTrans ((qmul_congr hA hD).eqTrans (embed_multiply (cell A i j) (entry d j)).eqSymm)
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix A M N) (matrix (diagMat N d) N N) i j)) ≐ qzero) := by
    ipra_enter [hk]
    refine .impI ?_
    let d₁ := Syn.shift d
    let A₁ := Syn.shift A
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let i₁ := Syn.shift i
    let j₁ := Syn.shift j
    let k : PTm (n + 1) := var 0
    let Δ := neg (k ≐ j₁) :: lt k N₁ :: Γ.map Fm.shift
    have hj₁ : Δ ⊢[PRAAx] lt j₁ N₁ := by
      simpa only [Δ, j₁, N₁, Fm.shift, subst_lt, Syn.shift] using hj.shift.wk.wk
    have hk₁ : Δ ⊢[PRAAx] lt k N₁ := Prf.hyp1
    have hD : Δ ⊢[PRAAx] cell (matrix (diagMat N₁ d₁) N₁ N₁) k j₁ ≐ qzero :=
      (matrix_lookup (diagMat N₁ d₁) N₁ N₁ k j₁ hk₁ hj₁).eqTrans
        ((embed_congr (diagMat_off N₁ d₁ k j₁ hk₁ hj₁ Prf.hyp0)).eqTrans embed_zero)
    have hbody := scalar_body_at (Γ := Δ) (matrix A₁ M₁ N₁) (matrix (diagMat N₁ d₁) N₁ N₁) i₁ j₁ k
    simpa only [Δ, d₁, A₁, M₁, N₁, i₁, j₁, k, Syn.shift] using
      hbody.eqTrans ((qmul_congr (.eqRefl _) hD).eqTrans (qmul_zero_right _))
  have hsum : Γ ⊢[PRAAx] scalarDot (matrix A M N) (matrix (diagMat N d) N N) N i j ≐
      embed (multiply (cell A i j) (entry d j)) :=
    qsum_single_term scalarBody N j
      (scalarData (matrix A M N) (matrix (diagMat N d) N N) i j)
      (embed (multiply (cell A i j) (entry d j))) hj (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp ((matMul_cell_embedding A (diagMat N d) M N N i j hi hj).eqTrans hsum)

/-! ## Section 6: `p`-Local Unimodularity -/

def unimodular (p A B m : PTm n) : Fm PTm n :=
  integralRect p A m m ⋏ integralRect p B m m ⋏
    matEq (matMul A B m m m) (identityMat m) m m ⋏
    matEq (matMul B A m m m) (identityMat m) m m

ipra_subst unimodular

theorem inverseAgreement_of_matEq_identity (A B m : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul A B m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] inverseAgreement A B m := by
  show Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct (matrix A m m) (matrix B m m) m)
    (identityTable m) m
  refine .allI (.impI (.allI (.impI ?_)))
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let m₂ := Syn.shift (Syn.shift m)
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  let E := lt (var 0) m₂ :: Δ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
  have hi' : E ⊢[PRAAx] lt (var 1) m₂ := by
    simpa only [E, m₂, Syn.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one] using
      (Order.shift_lt hi).wk
  have hj : E ⊢[PRAAx] lt (var 0) m₂ := Prf.hyp0
  have h₂ : E ⊢[PRAAx] matEq (matMul A₂ B₂ m₂ m₂ m₂) (identityMat m₂) m₂ m₂ := by
    simpa only [E, Δ, List.map_cons, A₂, B₂, m₂, Fm.shift, subst_matEq, subst_matMul,
      subst_identityMat, Syn.shift] using h.shift.shift.wk.wk
  have hcell : E ⊢[PRAAx] cell (matrixProduct (matrix A₂ m₂ m₂) (matrix B₂ m₂ m₂) m₂) (var 1) (var 0) ≐
      cell (identityTable m₂) (var 1) (var 0) := by
    have hL := (product_lookup (matrix A₂ m₂ m₂) (matrix B₂ m₂ m₂) m₂ (var 1) (var 0) hi' hj).eqTrans
      ((matMul_cell_embedding A₂ B₂ m₂ m₂ m₂ (var 1) (var 0) hi' hj).eqSymm.eqTrans
        (embed_equal _ _ (matEq_at h₂ hi' hj)))
    refine hL.eqTrans ?_
    refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
    · have hI := (embed_congr (identityMat_diag m₂ (var 1) (var 0) hi'.wk hj.wk Prf.hyp0)).eqTrans embed_one
      have hT := (identity_lookup m₂ (var 1) (var 0) hi'.wk hj.wk).eqTrans
        (GaussianRationalLagrangeCardinals.delta_equal (var 1) (var 0) Prf.hyp0)
      exact hI.eqTrans hT.eqSymm
    · have hI := (embed_congr (identityMat_off m₂ (var 1) (var 0) hi'.wk hj.wk Prf.hyp0)).eqTrans embed_zero
      have hT := (identity_lookup m₂ (var 1) (var 0) hi'.wk hj.wk).eqTrans
        (GaussianRationalLagrangeCardinals.delta_unequal (var 1) (var 0) Prf.hyp0)
      exact hI.eqTrans hT.eqSymm
  simpa only [E, Δ, List.map_cons, A₂, B₂, m₂, Syn.shift, subst_matrixProduct, subst_matrix,
    GaussianScalarIdentityDeterminant.subst_identityTable, subst_cell,
    Fin.succ_zero_eq_one, Syn.subst_var] using
    GaussianRationalValueEquality.equal_values_of_recode_equal _ _
      (GaussianTranslatedNonconstant.recode_congr hcell)

theorem unimodular_det_unit (p A B m : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hu : Γ ⊢[PRAAx] unimodular p A B m) :
    Γ ⊢[PRAAx] nonzero (determinant A m) ⋏ ZT.eq (value p (determinant A m)) (ZT.ofNat zero) :=
  determinant_unit_of_integral_inverse p A B m hp
    (integralMatrix_of_integralRect (.andE₁ hu))
    (integralMatrix_of_integralRect (.andE₁ (.andE₂ hu)))
    (inverseAgreement_of_matEq_identity A B m (.andE₁ (.andE₂ (.andE₂ hu))))

theorem unimodular_identity (p m : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p) :
    Γ ⊢[PRAAx] unimodular p (identityMat m) (identityMat m) m :=
  .andI (integralRect_identityMat p m hp)
    (.andI (integralRect_identityMat p m hp)
      (.andI (matMul_id_left (identityMat m) m m) (matMul_id_left (identityMat m) m m)))

theorem unimodular_symm (p A B m : PTm n) (hu : Γ ⊢[PRAAx] unimodular p A B m) :
    Γ ⊢[PRAAx] unimodular p B A m :=
  .andI (.andE₁ (.andE₂ hu))
    (.andI (.andE₁ hu)
      (.andI (.andE₂ (.andE₂ (.andE₂ hu))) (.andE₁ (.andE₂ (.andE₂ hu)))))

theorem unimodular_comp (p A1 B1 A2 B2 m : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (h1 : Γ ⊢[PRAAx] unimodular p A1 B1 m)
    (h2 : Γ ⊢[PRAAx] unimodular p A2 B2 m) :
    Γ ⊢[PRAAx] unimodular p (matMul A1 A2 m m m) (matMul B2 B1 m m m) m := by
  have hiA1 := Prf.andE₁ h1
  have hiB1 := Prf.andE₁ (Prf.andE₂ h1)
  have hAB1 := Prf.andE₁ (Prf.andE₂ (Prf.andE₂ h1))
  have hBA1 := Prf.andE₂ (Prf.andE₂ (Prf.andE₂ h1))
  have hiA2 := Prf.andE₁ h2
  have hiB2 := Prf.andE₁ (Prf.andE₂ h2)
  have hAB2 := Prf.andE₁ (Prf.andE₂ (Prf.andE₂ h2))
  have hBA2 := Prf.andE₂ (Prf.andE₂ (Prf.andE₂ h2))
  have leftEq : Γ ⊢[PRAAx]
      matEq (matMul (matMul A1 A2 m m m) (matMul B2 B1 m m m) m m m) (identityMat m) m m :=
    matEq_trans (matMul_assoc A1 A2 (matMul B2 B1 m m m) m m m m)
      (matEq_trans (matMul_congr_right A1 m m m (matMul_assoc A2 B2 B1 m m m m |> matEq_symm))
        (matEq_trans (matMul_congr_right A1 m m m
          (matEq_trans (matMul_congr_left B1 m m m hAB2) (matMul_id_left B1 m m))) hAB1))
  have rightEq : Γ ⊢[PRAAx]
      matEq (matMul (matMul B2 B1 m m m) (matMul A1 A2 m m m) m m m) (identityMat m) m m :=
    matEq_trans (matMul_assoc B2 B1 (matMul A1 A2 m m m) m m m m)
      (matEq_trans (matMul_congr_right B2 m m m (matMul_assoc B1 A1 A2 m m m m |> matEq_symm))
        (matEq_trans (matMul_congr_right B2 m m m
          (matEq_trans (matMul_congr_left A2 m m m hBA1) (matMul_id_left A2 m m))) hBA2))
  exact .andI (integralRect_matMul p A1 A2 m m m hp hiA1 hiA2)
    (.andI (integralRect_matMul p B2 B1 m m m hp hiB2 hiB1) (.andI leftEq rightEq))

theorem unimodular_congr (p A A' B B' m : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hwA' : Γ ⊢[PRAAx] wellFormedRect A' m m)
    (hwB' : Γ ⊢[PRAAx] wellFormedRect B' m m)
    (hAA' : Γ ⊢[PRAAx] matEq A A' m m)
    (hBB' : Γ ⊢[PRAAx] matEq B B' m m)
    (hu : Γ ⊢[PRAAx] unimodular p A B m) :
    Γ ⊢[PRAAx] unimodular p A' B' m := by
  have hiA' := integralRect_congr_matEq p A' A m m hp hwA' (matEq_symm hAA') (.andE₁ hu)
  have hiB' := integralRect_congr_matEq p B' B m m hp hwB' (matEq_symm hBB') (.andE₁ (.andE₂ hu))
  have hAB : Γ ⊢[PRAAx] matEq (matMul A' B' m m m) (identityMat m) m m :=
    matEq_trans (matMul_congr_left B' m m m (matEq_symm hAA'))
      (matEq_trans (matMul_congr_right A m m m (matEq_symm hBB')) (.andE₁ (.andE₂ (.andE₂ hu))))
  have hBA : Γ ⊢[PRAAx] matEq (matMul B' A' m m m) (identityMat m) m m :=
    matEq_trans (matMul_congr_left A' m m m (matEq_symm hBB'))
      (matEq_trans (matMul_congr_right B m m m (matEq_symm hAA')) (.andE₂ (.andE₂ (.andE₂ hu))))
  exact .andI hiA' (.andI hiB' (.andI hAB hBA))

#print axioms qsum_single_term
#print axioms qsum_two_terms
#print axioms qsum_split
#print axioms matMul_cell
#print axioms matMul_assoc
#print axioms determinant_congr_matEq
#print axioms determinant_matMul
#print axioms integralRect_matMul
#print axioms matMul_id_left
#print axioms matMul_id_right
#print axioms determinant_identityMat
#print axioms determinant_conj_inv
#print axioms unimodular_det_unit
#print axioms unimodular_comp

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
