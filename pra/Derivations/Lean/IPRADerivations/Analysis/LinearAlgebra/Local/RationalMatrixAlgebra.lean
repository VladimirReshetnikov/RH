import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalZeroPadding
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareComposition
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeIntegralTransfer
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarIdentityDeterminant
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.SingleTerm
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableExt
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
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner
  (qzero subst_qzero qadd subst_qadd qmul subst_qmul canonical subst_canonical canonical_congr
   qadd_canonical)
open GaussianRationalSyntheticDivision (qone subst_qone qzero_canonical qzero_add qadd_congr qmul_congr)
open GaussianReciprocalHorner (qadd_zero_right qmul_one_right qadd_commutative)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalMatrixFiniteSums
  (scalarDot subst_scalarDot subst_matrixProduct scalarBody scalarData subst_scalarData scalar_body_at)
open RationalRowSpanGaussianEmbedding
  (matrix subst_matrix matrix_lookup combinationAt subst_combinationAt columnBody)
open RationalGaussianEmbedding
  (scalarZero scalarOne embed subst_embed embed_eq_iff embed_congr embed_equal embed_zero
    embed_one embed_add embed_multiply embed_canonical)
open GaussianScalarDeterminant (scalarRowEqual scalarCellsEqual subst_scalarCellsEqual)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant determinant_embedding)
open RationalMatrixProductDeterminant (product subst_product determinant_product)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRightMapCode (right_map_compose right_map_congr)
open GaussianScalarIdentityDeterminant (identityTable identity_lookup identity_det)
open RationalDeterminantPrimeIntegral
  (integral subst_integral integralMatrix
    integral_multiply integral_sum integral_normalize inverseAgreement
    determinant_unit_of_integral_inverse)
open RationalPrimeValuation (nonzero value)
open RationalPrimeValuationOrder (not_dvd_one_of_prime)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_of_eq rationalEq_recode
  multiply_zero_left multiply_zero_right multiply_one_left multiply_one_right)
open RationalArithmetic (multiply select subst_select)
open RationalAlgebra (multiply_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inst2_congr (f : PTm 2) {a a' x x' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] inst2 f a x ≐ inst2 f a' x' := by
  ipra_congr (inst2 f (var 0) (var 1) : PTm 2) with [ha, hx] using [subst_inst2]

theorem cell_congr {A A' i i' j j' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hi : Γ ⊢[PRAAx] i ≐ i') (hj : Γ ⊢[PRAAx] j ≐ j') :
    Γ ⊢[PRAAx] cell A i j ≐ cell A' i' j' :=
  GaussianScalarColumnSelection.cell_congr hA hi hj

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
    simpa only [N', c', x', Syn.shift] using hzero.allOpen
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
    simpa only [N', a', b', x', Syn.shift] using hzero.allOpen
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

def matMul (A B M N K : PTm n) : PTm n := RationalRectangularProduct.rect A B M N K

ipra_subst matMul [RationalRectangularProduct.subst_rect]

theorem matMul_congr {A A' B B' M M' N N' K K' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B')
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N') (hK : Γ ⊢[PRAAx] K ≐ K') :
    Γ ⊢[PRAAx] matMul A B M N K ≐ matMul A' B' M' N' K' := by
  ipra_congr (matMul (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with [hA, hB, hM, hN, hK]

theorem matMul_cell (A B M N K i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] cell (matMul A B M N K) i j ≐ combinationAt B N (entry A i) j :=
  RationalRectangularProduct.lookup A B M N K i j hi hj

theorem matMul_cell_embedding (A B M N K i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] embed (cell (matMul A B M N K) i j) ≐
      scalarDot (matrix A M N) (matrix B N K) N i j :=
  RationalRectangularProduct.embedded_dot A B M N K i j hi hj

theorem matMul_cell_rightMap (A B M N K i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] embed (cell (matMul A B M N K) i j) ≐
      cell (rightMap (matrix A M N) (matrix B N K) M N K) i j :=
  RationalRectangularProduct.embedded A B M N K i j hi hj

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
  ipra_specialize h at i as row with [hi] using [matEq]
  ipra_elim row at j with [hj] using [matEqRow]

/-- To compare two entries, look up their codes and compare the represented rationals. -/
theorem rationalEq_of_lookups {A B i j x y : PTm n}
    (ha : Γ ⊢[PRAAx] cell A i j ≐ x) (hb : Γ ⊢[PRAAx] cell B i j ≐ y)
    (hxy : Γ ⊢[PRAAx] rationalEq x y) :
    Γ ⊢[PRAAx] rationalEq (cell A i j) (cell B i j) :=
  RationalArgmin.rationalEq_congr ha.eqSymm hb.eqSymm hxy

theorem matEq_intro (A B M N : PTm n)
    (h : (lt (var 0) (Syn.shift (Syn.shift N)) :: lt (var 1) (Syn.shift (Syn.shift M)) ::
      Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx]
      rationalEq (cell (Syn.shift (Syn.shift A)) (var 1) (var 0))
        (cell (Syn.shift (Syn.shift B)) (var 1) (var 0))) :
    Γ ⊢[PRAAx] matEq A B M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq]
  exact h

/-- The Gaussian embedding reduces each fraction and packs a fresh rectangle.
Its code classifies rational matrices up to entrywise equality, even for
noncanonical fractions and arbitrary input shapes. -/
theorem matrix_eq_iff (A B M N : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (matrix A M N ≐ matrix B M N) (matEq A B M N) := by
  refine .andI ?_ ?_
  · ipra_enter [h]
    unfold matEq matEqRow
    ipra_enter [hi,hj] with [h] using [subst_matrix]
    exact (embed_eq_iff _ _).iffMp ((matrix_lookup _ _ _ _ _ hi hj).eqSymm.eqTrans
      ((cell_congr h (.eqRefl _) (.eqRefl _)).eqTrans (matrix_lookup _ _ _ _ _ hi hj)))
  · ipra_enter [h]
    ipra_table_ext [hi,hj] with [h] using [subst_matEq, subst_matrix]
    exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans
      ((embed_equal _ _ (matEq_at h hi hj)).eqTrans (matrix_lookup _ _ _ _ _ hi hj).eqSymm)

theorem matEq_decidable (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq A B M N ⋎ neg (matEq A B M N) :=
  .orE (eq_or_ne (matrix A M N) (matrix B M N))
    (.orI₁ ((matrix_eq_iff _ _ _ _).iffMp Prf.hyp0))
    (.orI₂ (.impI (Prf.hyp1.impE ((matrix_eq_iff _ _ _ _).iffMpr Prf.hyp0))))

theorem matEq_refl (A M N : PTm n) : Γ ⊢[PRAAx] matEq A A M N :=
  matEq_intro A A M N (rationalEq_refl _)

theorem matEq_symm {A B M N : PTm n} (h : Γ ⊢[PRAAx] matEq A B M N) :
    Γ ⊢[PRAAx] matEq B A M N :=
  (matrix_eq_iff _ _ _ _).iffMp ((matrix_eq_iff _ _ _ _).iffMpr h).eqSymm

theorem matEq_trans {A B C M N : PTm n} (h₁ : Γ ⊢[PRAAx] matEq A B M N)
    (h₂ : Γ ⊢[PRAAx] matEq B C M N) : Γ ⊢[PRAAx] matEq A C M N :=
  (matrix_eq_iff _ _ _ _).iffMp (((matrix_eq_iff _ _ _ _).iffMpr h₁).eqTrans
    ((matrix_eq_iff _ _ _ _).iffMpr h₂))

theorem matEq_of_eq {A B M N : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) : Γ ⊢[PRAAx] matEq A B M N := by
  ipra_rw [h] using [subst_matEq]
  exact matEq_refl _ _ _

theorem matEq_congr {A A' B B' M M' N N' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B')
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N')
    (h : Γ ⊢[PRAAx] matEq A B M N) : Γ ⊢[PRAAx] matEq A' B' M' N' := by
  ipra_eqSubsts (matEq (var 0) (var 1) (var 2) (var 3) : Fm PTm 4) with [hA, hB, hM, hN] from h
    using [subst_matEq]

/-- The two square-product interfaces use the very same table program. -/
theorem matMul_square (A B m : PTm n) : Γ ⊢[PRAAx] matMul A B m m m ≐ product A B m :=
  .eqRefl _

@[deprecated_arg hi _hi (since := "2026-12-21"), deprecated_arg hj _hj (since := "2026-12-21")]
theorem matMul_square_cell (A B m i j : PTm n) (_hi : Γ ⊢[PRAAx] lt i m) (_hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matMul A B m m m) i j ≐ cell (product A B m) i j :=
  cell_congr (matMul_square A B m) (.eqRefl _) (.eqRefl _)

theorem matEq_matMul_product (A B m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A B m m m) (product A B m) m m :=
  matEq_of_eq (matMul_square A B m)

theorem scalar_dot_congr_cells (A A' B B' N i j : PTm n)
    (hA : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      cell (Syn.shift A) (Syn.shift i) (var 0) ≐ cell (Syn.shift A') (Syn.shift i) (var 0)))
    (hB : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      cell (Syn.shift B) (var 0) (Syn.shift j) ≐ cell (Syn.shift B') (var 0) (Syn.shift j))) :
    Γ ⊢[PRAAx] scalarDot A B N i j ≐ scalarDot A' B' N i j := by
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded scalarBody scalarBody N
    (scalarData A B i j) (scalarData A' B' i j) ?_
  ipra_enter [hk] using [subst_scalarData, subst_inst2]
  refine (scalar_body_at _ _ _ _ _).eqTrans ?_
  exact (qmul_congr (hA.allOpen.wk.impE hk) (hB.allOpen.wk.impE hk)).eqTrans
    (scalar_body_at _ _ _ _ _).eqSymm

/-- Embedding a rectangular product gives exactly the Gaussian product code. -/
theorem matrix_matMul (A B M N K : PTm n) : Γ ⊢[PRAAx]
    matrix (matMul A B M N K) M K ≐ rightMap (matrix A M N) (matrix B N K) M N K :=
  RationalRectangularProduct.matrix_rect A B M N K

/-- Entrywise equality is preserved when both factors of a rectangular product change. -/
theorem matEq_matMul {A A' B B' M K N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' M K) (hB : Γ ⊢[PRAAx] matEq B B' K N) :
    Γ ⊢[PRAAx] matEq (matMul A B M K N) (matMul A' B' M K N) M N :=
  (matrix_eq_iff _ _ _ _).iffMp ((matrix_matMul A B M K N).eqTrans
    ((right_map_congr M K N ((matrix_eq_iff _ _ _ _).iffMpr hA)
      ((matrix_eq_iff _ _ _ _).iffMpr hB)).eqTrans (matrix_matMul A' B' M K N).eqSymm))

theorem matMul_congr_left {A A' : PTm n} (B M N K : PTm n)
    (h : Γ ⊢[PRAAx] matEq A A' M N) :
    Γ ⊢[PRAAx] matEq (matMul A B M N K) (matMul A' B M N K) M K :=
  matEq_matMul h (matEq_refl B N K)

theorem matMul_congr_right (A : PTm n) {B B' : PTm n} (M N K : PTm n)
    (h : Γ ⊢[PRAAx] matEq B B' N K) :
    Γ ⊢[PRAAx] matEq (matMul A B M N K) (matMul A B' M N K) M K :=
  matEq_matMul (matEq_refl A M N) h

theorem matMul_assoc (A B C M N K L : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matMul A B M N K) C M K L) (matMul A (matMul B C N K L) M N L) M L := by
  refine (matrix_eq_iff _ _ _ _).iffMp ?_
  ipra_rw [matrix_matMul (matMul A B M N K) C M K L, matrix_matMul A (matMul B C N K L) M N L,
    matrix_matMul A B M N K, matrix_matMul B C N K L] using [subst_rightMap]
  exact right_map_compose _ _ _ _ _ _ _

/-! ## Section 4: Determinants and `p`-Integrality -/

private theorem scalarCellsEqual_of_code {A B : PTm n} (m : PTm n) (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] scalarCellsEqual A B m := by
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [_hi,_hj] with [e] using [GaussianRationalValueEquality.subst_valueEqual]
  exact GaussianRationalValueEquality.value_equal_of_code (cell_congr e (.eqRefl _) (.eqRefl _))

theorem scalarCellsEqual_of_matEq (A B m : PTm n) (h : Γ ⊢[PRAAx] matEq A B m m) :
    Γ ⊢[PRAAx] scalarCellsEqual (matrix A m m) (matrix B m m) m :=
  scalarCellsEqual_of_code _ ((matrix_eq_iff _ _ _ _).iffMpr h)

theorem determinant_congr {A A' m m' : PTm n} (hA : Γ ⊢[PRAAx] A ≐ A')
    (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] determinant A m ≐ determinant A' m' := by
  ipra_congr (determinant (var 0) (var 1) : PTm 2) with [hA, hm] using [subst_determinant]

theorem determinant_congr_matEq (A B m : PTm n) (h : Γ ⊢[PRAAx] matEq A B m m) :
    Γ ⊢[PRAAx] rationalEq (determinant A m) (determinant B m) :=
  (RationalScalarDeterminantGaussianEmbedding.determinant_equality_iff _ _ _ _).iffMpr (by
    ipra_rw [(matrix_eq_iff _ _ _ _).iffMpr h] using [GaussianScalarDeterminant.subst_scalarDet])

theorem determinant_matMul (A B m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (matMul A B m m m) m)
      (multiply (determinant A m) (determinant B m)) :=
  determinant_product A B m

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

/-- An equality test between indices preserves integrality of both alternatives. -/
theorem integral_choice {p i j a b : PTm n}
    (ha : Γ ⊢[PRAAx] integral p a) (hb : Γ ⊢[PRAAx] integral p b) :
    Γ ⊢[PRAAx] integral p (condVal (isEq i j) a b) :=
  .orE (eq_or_ne i j)
    (integral_congr (.eqRefl _) (condVal_one (isEq_of_eq Prf.hyp0)).eqSymm ha.wk)
    (integral_congr (.eqRefl _) (condVal_zero (isEq_of_ne Prf.hyp0)).eqSymm hb.wk)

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
  unfold integralRect integralRectRow
  ipra_enter [hi, hj] with [hp, hw, heq, hB] using
    [subst_integral, subst_cell, AnalyticNumberTheory.Fermat.subst_prime, subst_wellFormedRect,
      subst_matEq, subst_integralRect]
  exact integral_of_rationalEq hp (wellFormedRect_at hw hi hj)
    (matEq_at heq hi hj) (integralRect_at hB hi hj)

-- At equal dimensions the rectangular and square integrality formulas coincide definitionally.
theorem integralMatrix_of_integralRect {p A m : PTm n} (h : Γ ⊢[PRAAx] integralRect p A m m) :
    Γ ⊢[PRAAx] integralMatrix p A m := h

theorem integralRect_of_integralMatrix {p A m : PTm n} (h : Γ ⊢[PRAAx] integralMatrix p A m) :
    Γ ⊢[PRAAx] integralRect p A m m := h

private theorem matMul_term (A B i j k : PTm n) :
    Γ ⊢[PRAAx] inst2 columnBody k (GaussianRationalRowSpan.columnData B (entry A i) j) ≐
      multiply (cell A i k) (cell B k j) :=
  RationalRowSpanGaussianEmbedding.column_body_at B (entry A i) j k

theorem integralRect_matMul (p A B M N K : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A M N) (hB : Γ ⊢[PRAAx] integralRect p B N K) :
    Γ ⊢[PRAAx] integralRect p (matMul A B M N K) M K := by
  unfold integralRect integralRectRow
  ipra_enter [hi, hj] with [hp, hA, hB] using
    [subst_matMul, subst_integralRect, subst_integral, subst_cell, AnalyticNumberTheory.Fermat.subst_prime]
  refine integral_congr (.eqRefl _) (matMul_cell _ _ _ _ _ _ _ hi hj).eqSymm ?_
  unfold combinationAt
  refine integral_sum columnBody _ _ _ hp ?_
  unfold RationalDeterminantPrimeIntegral.integralTerms
  ipra_enter [hk] with [hp, hA, hB, hi, hj] using
    [AnalyticNumberTheory.Fermat.subst_prime, subst_integralRect, subst_integral, subst_entry,
      GaussianRationalRowSpan.subst_columnData, subst_inst2]
  exact integral_congr (.eqRefl _) (matMul_term _ _ _ _ _).eqSymm
    (integral_multiply _ _ _ hp (integralRect_at hA hi hk) (integralRect_at hB hk hj))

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
  unfold integralRect integralRectRow
  ipra_enter [hi, hj] with [hp] using
    [subst_cell, subst_integral, subst_identityMat, AnalyticNumberTheory.Fermat.subst_prime]
  exact integral_congr (.eqRefl _) (identityMat_at _ _ _ hi hj).eqSymm
    (integral_choice (integral_one _ hp) (integral_zero _ hp))

theorem wellFormedRect_identityMat (m : PTm n) :
    Γ ⊢[PRAAx] wellFormedRect (identityMat m) m m := by
  unfold wellFormedRect wellFormedRow
  ipra_enter [hi, hj] using [subst_cell, RationalNormalForm.subst_wellFormed, subst_identityMat]
  ipra_scope [i, j] _ _
  ipra_cases (eq_or_ne i j) as [he, hne] with [hi, hj]
  · exact wellFormed_congr (identityMat_diag _ _ _ hi hj he) wellFormed_scalarOne
  · exact wellFormed_congr (identityMat_off _ _ _ hi hj hne) wellFormed_scalarZero

/-- Equal summands give literally equal product entries. Only the inner dimension
must agree, so the two entries can belong to different rectangles. -/
theorem matMul_cell_ext {A B C D M N P Q K i j r s : PTm n}
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (hr : Γ ⊢[PRAAx] lt r P) (hs : Γ ⊢[PRAAx] lt s Q)
    (terms : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶
      multiply (cell (Syn.shift A) (Syn.shift i) (var 0)) (cell (Syn.shift B) (var 0) (Syn.shift j)) ≐
      multiply (cell (Syn.shift C) (Syn.shift r) (var 0)) (cell (Syn.shift D) (var 0) (Syn.shift s)))) :
    Γ ⊢[PRAAx] cell (matMul A B M K N) i j ≐ cell (matMul C D P K Q) r s := by
  refine (matMul_cell _ _ _ _ _ _ _ hi hj).eqTrans ?_
  refine Prf.eqTrans ?_ (matMul_cell _ _ _ _ _ _ _ hr hs).eqSymm
  unfold combinationAt
  refine RationalFiniteSum.sum_ext columnBody columnBody K _ _ ?_
  unfold RationalFiniteSum.termwiseEq
  ipra_enter [hk] using [GaussianRationalRowSpan.subst_columnData, subst_entry,
    RationalFiniteSum.subst_term, subst_rationalEq]
  exact rationalEq_of_eq ((matMul_term _ _ _ _ _).eqTrans
    ((terms.allOpen.wk.impE hk).eqTrans (matMul_term _ _ _ _ _).eqSymm))

/-- Drop a zero tail of summands and compare the remaining prefix. -/
theorem matMul_cell_prefix {A B C D M K N P m Q i j r s : PTm n}
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (hr : Γ ⊢[PRAAx] lt r P) (hs : Γ ⊢[PRAAx] lt s Q) (hm : Γ ⊢[PRAAx] le m K)
    (tail : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶ le (Syn.shift m) (var 0) ⟶
      multiply (cell (Syn.shift A) (Syn.shift i) (var 0)) (cell (Syn.shift B) (var 0) (Syn.shift j)) ≐ scalarZero))
    (head : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      multiply (cell (Syn.shift A) (Syn.shift i) (var 0)) (cell (Syn.shift B) (var 0) (Syn.shift j)) ≐
      multiply (cell (Syn.shift C) (Syn.shift r) (var 0)) (cell (Syn.shift D) (var 0) (Syn.shift s)))) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A B M K N) i j) (cell (matMul C D P m Q) r s) := by
  refine rationalEq_of_eq (Prf.eqTrans ?_ (matMul_cell_ext hi hj hr hs head))
  refine (matMul_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ (matMul_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  unfold combinationAt
  refine RationalSumZero.drop_tail columnBody m K _ hm ?_
  unfold RationalSumZero.zeroTail
  ipra_enter [hk, hmk] using [GaussianRationalRowSpan.subst_columnData,subst_entry,subst_inst2]
  exact (matMul_term _ _ _ _ _).eqTrans ((tail.allOpen.wk.wk.impE hk).impE hmk)

/-- Drop a zero prefix of summands and compare the shifted suffix. -/
theorem matMul_cell_suffix {A B C D M u v N P Q i j r s : PTm n}
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (hr : Γ ⊢[PRAAx] lt r P) (hs : Γ ⊢[PRAAx] lt s Q)
    (head : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift u) ⟶
      multiply (cell (Syn.shift A) (Syn.shift i) (var 0)) (cell (Syn.shift B) (var 0) (Syn.shift j)) ≐ scalarZero))
    (tail : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift v) ⟶
      multiply (cell (Syn.shift A) (Syn.shift i) (Syn.shift u + var 0))
        (cell (Syn.shift B) (Syn.shift u + var 0) (Syn.shift j)) ≐
      multiply (cell (Syn.shift C) (Syn.shift r) (var 0)) (cell (Syn.shift D) (var 0) (Syn.shift s)))) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A B M (u + v) N) i j) (cell (matMul C D P v Q) r s) := by
  refine rationalEq_of_eq ((matMul_cell _ _ _ _ _ _ _ hi hj).eqTrans ?_)
  refine Prf.eqTrans ?_ (matMul_cell _ _ _ _ _ _ _ hr hs).eqSymm
  unfold combinationAt
  refine RationalSumZero.drop_prefix columnBody columnBody u v _ _ ?_ ?_
  · ipra_enter [hk] using [GaussianRationalRowSpan.subst_columnData,subst_entry,subst_inst2]
    exact (matMul_term _ _ _ _ _).eqTrans (head.allOpen.wk.impE hk)
  · ipra_enter [hk] using [GaussianRationalRowSpan.subst_columnData,subst_entry,subst_inst2]
    exact (matMul_term _ _ _ _ _).eqTrans
      ((tail.allOpen.wk.impE hk).eqTrans (matMul_term _ _ _ _ _).eqSymm)

/-- A product entry vanishes if each of its summands vanishes. -/
theorem matMul_cell_zero {A B M N K i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K)
    (off : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      multiply (cell (Syn.shift A) (Syn.shift i) (var 0))
        (cell (Syn.shift B) (var 0) (Syn.shift j)) ≐ scalarZero)) :
    Γ ⊢[PRAAx] cell (matMul A B M N K) i j ≐ scalarZero := by
  refine (matMul_cell A B M N K i j hi hj).eqTrans ?_
  unfold combinationAt
  refine RationalSumZero.sum_of_zero columnBody _ _ ?_
  ipra_enter [hr] using [GaussianRationalRowSpan.subst_columnData, subst_entry, subst_inst2]
  exact (matMul_term _ _ _ _ _).eqTrans (off.allOpen.wk.impE hr)

/-- A single surviving summand gives the exact encoded product of the two entries. -/
theorem matMul_cell_single {A B M N K i j k : PTm n}
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) (hk : Γ ⊢[PRAAx] lt k N)
    (off : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift k) ⟶
      multiply (cell (Syn.shift A) (Syn.shift i) (var 0))
        (cell (Syn.shift B) (var 0) (Syn.shift j)) ≐ scalarZero)) :
    Γ ⊢[PRAAx] cell (matMul A B M N K) i j ≐ multiply (cell A i k) (cell B k j) := by
  refine (matMul_cell A B M N K i j hi hj).eqTrans ?_
  unfold combinationAt
  refine RationalSumSingle.sum_value columnBody _ _ _ _ hk ?_ (matMul_term A B i j k)
    (RationalArithmetic.multiply_guard _ _)
  unfold RationalSumSingle.supportedAt
  ipra_enter [hr, hne] using [GaussianRationalRowSpan.subst_columnData, subst_entry, subst_inst2]
  exact (matMul_term _ _ _ _ _).eqTrans ((off.allOpen.wk.wk.impE hr).impE hne)

private theorem embedded_product_term {A B M K N i j k : PTm n}
    (hi : Γ ⊢[PRAAx] lt i M) (hk : Γ ⊢[PRAAx] lt k K) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst2 scalarBody k (scalarData (matrix A M K) (matrix B K N) i j) ≐
      embed (multiply (cell A i k) (cell B k j)) :=
  (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (matrix_lookup _ _ _ _ _ hi hk) (matrix_lookup _ _ _ _ _ hk hj)).eqTrans
      (embed_multiply _ _).eqSymm)

/-- Evaluate a product entry with two possible nonzero summands, in either order. -/
theorem matMul_cell_pair {A B M K N i j a b : PTm n}
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (ha : Γ ⊢[PRAAx] lt a K) (hb : Γ ⊢[PRAAx] lt b K) (hne : Γ ⊢[PRAAx] neg (a ≐ b))
    (off : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶ neg (var 0 ≐ Syn.shift a) ⟶
      neg (var 0 ≐ Syn.shift b) ⟶
      multiply (cell (Syn.shift A) (Syn.shift i) (var 0)) (cell (Syn.shift B) (var 0) (Syn.shift j)) ≐ scalarZero)) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A B M K N) i j)
      (RationalArithmetic.add (multiply (cell A i a) (cell B a j)) (multiply (cell A i b) (cell B b j))) := by
  refine (embed_eq_iff _ _).iffMp ((matMul_cell_embedding _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (embed_add _ _).eqSymm))
  unfold scalarDot
  refine qsum_two_terms scalarBody K a b _ _ _ ha hb hne (embed_canonical _) (embed_canonical _)
    (embedded_product_term hi ha hj) (embedded_product_term hi hb hj) ?_
  ipra_enter [hk, hka, hkb] with [hi, hj] using [subst_scalarData, subst_matrix, subst_qzero, subst_inst2]
  refine (embedded_product_term hi hk hj).eqTrans ?_
  exact (embed_congr (((off.allOpen.wk.wk.wk.impE hk).impE hka).impE hkb)).eqTrans embed_zero

theorem matMul_id_left (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (identityMat M) A M M N) A M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_matMul, subst_identityMat, subst_cell, subst_rationalEq]
  refine rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_recode _)
  refine (matMul_cell_single hi hj hi ?_).eqTrans
    ((multiply_congr (identityMat_diag _ _ _ hi hi (.eqRefl _)) (.eqRefl _)).eqTrans
      (multiply_one_left _))
  ipra_enter [hk, hne] with [hi] using [subst_identityMat]
  exact (multiply_congr (identityMat_off _ _ _ hi hk (Order.ne_symm hne)) (.eqRefl _)).eqTrans
    (multiply_zero_left _)

theorem matMul_id_right (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A (identityMat N) M N N) A M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_matMul, subst_identityMat, subst_cell, subst_rationalEq]
  refine rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_recode _)
  refine (matMul_cell_single hi hj hj ?_).eqTrans
    ((multiply_congr (.eqRefl _) (identityMat_diag _ _ _ hj hj (.eqRefl _))).eqTrans
      (multiply_one_right _))
  ipra_enter [hk, hne] with [hj] using [subst_identityMat]
  exact (multiply_congr (.eqRefl _) (identityMat_off _ _ _ hk hj hne)).eqTrans
    (multiply_zero_right _)

/-- Compose two rectangular left inverses in reverse order. -/
theorem matMul_left_inverse {A B U V m b k : PTm n}
    (ha : Γ ⊢[PRAAx] matEq (matMul U A b m b) (identityMat b) b b)
    (hb : Γ ⊢[PRAAx] matEq (matMul V B k b k) (identityMat k) k k) :
    Γ ⊢[PRAAx] matEq (matMul (matMul V U k b m) (matMul A B m b k) k m k)
      (identityMat k) k k := by
  have cancel := matEq_trans (matEq_symm (matMul_assoc U A B b m b k))
    (matEq_trans (matMul_congr_left B b b k ha) (matMul_id_left B b k))
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right V k b k cancel) hb)

theorem embed_identity_entry {m i j : PTm n} (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (cell (identityMat m) i j) ≐ GaussianRationalFiberVandermonde.delta i j := by
  ipra_cases (eq_or_ne i j) as [he, hne] with [hi, hj]
  · exact (embed_congr (identityMat_diag _ _ _ hi hj he)).eqTrans
      (embed_one.eqTrans (GaussianRationalLagrangeCardinals.delta_equal i j he).eqSymm)
  · exact (embed_congr (identityMat_off _ _ _ hi hj hne)).eqTrans
      (embed_zero.eqTrans (GaussianRationalLagrangeCardinals.delta_unequal i j hne).eqSymm)

theorem matrix_identityMat (m : PTm n) :
    Γ ⊢[PRAAx] matrix (identityMat m) m m ≐ identityTable m := by
  ipra_table_ext [hi,hj] using [subst_matrix, subst_identityMat, GaussianScalarIdentityDeterminant.subst_identityTable]
  exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans
    ((embed_identity_entry hi hj).eqTrans (identity_lookup _ _ _ hi hj).eqSymm)

theorem determinant_identityMat (m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (identityMat m) m) scalarOne := by
  refine (embed_eq_iff _ _).iffMp ((determinant_embedding (identityMat m) m).eqTrans ?_)
  ipra_rw [matrix_identityMat m] using [GaussianScalarDeterminant.subst_scalarDet]
  exact (identity_det m).eqTrans embed_one.eqSymm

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
  unfold integralRect integralRectRow
  ipra_enter [hi, hj] with [hp, hd] using
    [subst_cell, subst_integral, subst_entry, subst_diagMat, subst_up_shift,
      AnalyticNumberTheory.Fermat.subst_prime]
  refine integral_congr (.eqRefl _) (diagMat_at _ _ _ _ hi hj).eqSymm
    (integral_choice ?_ (integral_zero _ hp))
  ipra_elim hd at (var 1) with [hi] using [subst_entry, subst_integral, Syn.subst_subst]

theorem matMul_diag_left (d A M N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (diagMat M d) A M M N) i j) (multiply (entry d i) (cell A i j)) := by
  refine rationalEq_of_eq ((matMul_cell_single hi hj hi ?_).eqTrans
    (multiply_congr (diagMat_diag _ _ _ _ hi hi (.eqRefl _)) (.eqRefl _)))
  ipra_enter [hk, hne] with [hi] using [subst_diagMat]
  exact (multiply_congr (diagMat_off _ _ _ _ hi hk (Order.ne_symm hne)) (.eqRefl _)).eqTrans
    (multiply_zero_left _)

theorem matMul_diag_right (A d M N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (diagMat N d) M N N) i j) (multiply (cell A i j) (entry d j)) := by
  refine rationalEq_of_eq ((matMul_cell_single hi hj hj ?_).eqTrans
    (multiply_congr (.eqRefl _) (diagMat_diag _ _ _ _ hj hj (.eqRefl _))))
  ipra_enter [hk, hne] with [hj] using [subst_diagMat]
  exact (multiply_congr (.eqRefl _) (diagMat_off _ _ _ _ hk hj hne)).eqTrans
    (multiply_zero_right _)

/-! ## Section 6: `p`-Local Unimodularity -/

def unimodular (p A B m : PTm n) : Fm PTm n :=
  integralRect p A m m ⋏ integralRect p B m m ⋏
    matEq (matMul A B m m m) (identityMat m) m m ⋏
    matEq (matMul B A m m m) (identityMat m) m m

ipra_subst unimodular

theorem inverseAgreement_of_matEq_identity (A B m : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul A B m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] inverseAgreement A B m := by
  have e := (matrix_eq_iff _ _ _ _).iffMpr h
  exact scalarCellsEqual_of_code m
    ((RationalMatrixProductDeterminant.matrix_product A B m).eqSymm.eqTrans
      (e.eqTrans (matrix_identityMat m)))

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
  ipra_obtain ⟨hiA1,hiB1,hAB1,hBA1⟩ := h1
  ipra_obtain ⟨hiA2,hiB2,hAB2,hBA2⟩ := h2
  exact .andI (integralRect_matMul p A1 A2 m m m hp hiA1 hiA2)
    (.andI (integralRect_matMul p B2 B1 m m m hp hiB2 hiB1)
      (.andI (matMul_left_inverse hAB2 hAB1) (matMul_left_inverse hBA1 hBA2)))

theorem unimodular_congr (p A A' B B' m : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hwA' : Γ ⊢[PRAAx] wellFormedRect A' m m)
    (hwB' : Γ ⊢[PRAAx] wellFormedRect B' m m)
    (hAA' : Γ ⊢[PRAAx] matEq A A' m m)
    (hBB' : Γ ⊢[PRAAx] matEq B B' m m)
    (hu : Γ ⊢[PRAAx] unimodular p A B m) :
    Γ ⊢[PRAAx] unimodular p A' B' m := by
  ipra_obtain ⟨hiA,hiB,hAB,hBA⟩ := hu
  exact .andI (integralRect_congr_matEq _ _ _ _ _ hp hwA' (matEq_symm hAA') hiA)
    (.andI (integralRect_congr_matEq _ _ _ _ _ hp hwB' (matEq_symm hBB') hiB)
      (.andI (matEq_trans (matEq_symm (matEq_matMul hAA' hBB')) hAB)
        (matEq_trans (matEq_symm (matEq_matMul hBB' hAA')) hBA)))

#print axioms qsum_single_term
#print axioms qsum_two_terms
#print axioms qsum_split
#print axioms matMul_cell
#print axioms rationalEq_of_lookups
#print axioms matrix_eq_iff
#print axioms matEq_decidable
#print axioms matMul_square
#print axioms matrix_matMul
#print axioms matEq_matMul
#print axioms matMul_assoc
#print axioms determinant_congr_matEq
#print axioms matrix_identityMat
#print axioms matMul_left_inverse
#print axioms determinant_matMul
#print axioms integral_choice
#print axioms integralRect_matMul
#print axioms matMul_cell_zero
#print axioms matMul_cell_single
#print axioms matMul_id_left
#print axioms matMul_id_right
#print axioms determinant_identityMat
#print axioms determinant_conj_inv
#print axioms unimodular_det_unit
#print axioms unimodular_comp

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
