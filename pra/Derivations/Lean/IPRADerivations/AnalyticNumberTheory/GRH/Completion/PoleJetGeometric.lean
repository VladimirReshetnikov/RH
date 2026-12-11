import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelGermPole
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

/-!
# The low coefficients of the finite geometric sum of a linear table

Notation of `PrimeWindowTowerModelGeometric` (the module `GaussianModelGeometric`): `stage C N K j` is the coefficient table (descending
coefficients) of `Σ_{m ≤ j} C^m` for `j ≤ K`, built from the stored powers
`GaussianRationalPolynomialPowers.powerPrefix C N K m`, and `table C N K = stage C N K K`.

## Results (arbitrary terms, arbitrary context)

* `prefix_cap`, `stage_cap`: **the stored power `C^j` and the stage `j` do not depend on the cap**:
  `powerPrefix C N K j ≐ powerPrefix C N K' j` and `stage C N K j ≐ stage C N K' j` for `j ≤ K`,
  `j ≤ K'` (any stored degree `N`);
* `stage_entry_succ`: for a linear table (`N = 1`) and `e ≤ j`, the coefficient of the exponent `e`
  of the stage `j + 1` is that of the stage `j` plus that of the stored power `C^(j+1)`;
* `scaled_coefficient_zero`: `u·(P·Q)_k = 0` if `u` times every term of the convolution is zero
  (`annihilated`);
* `power_lower_zero`: **if `u·C_1 = 0` for the constant coefficient `C_1 = entry C one` of a linear
  table, then `u` times every coefficient of `C^m` except the leading one is zero**:
  `qmul u (entry (powerPrefix C one K m) t) ≐ qzero` for `1 ≤ t ≤ m ≤ K`;
* `scaled_stage_low`, `scaled_table_low`: **under the same hypothesis `u` times the coefficient of
  the exponent `e ≤ J` of the geometric sum does not depend on the cap**:

      `qmul u (entry (table C one d) (monus d e)) ≐ qmul u (entry (table C one J) (monus J e))`

  for `e ≤ J ≤ d`.

## What is not claimed

Without the factor `u` the statement is false: the constant coefficient of `Σ_{m ≤ d} C^m` is
`Σ_{m ≤ d} C_1^m`, which depends on `d` unless `C_1 = 0`. The hypothesis `u·C_1 = 0` is an input;
`PoleJetGerm` derives it for the reciprocal table of a linear table. Only `N = 1` is treated from
`stage_entry_succ` on. Nothing here refers to the pole germs: the statements are about the
geometric sum of an arbitrary stored linear table.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleJetGeometric

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianRationalHorner (qzero qadd qmul qmul_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalPolynomialPowers (powerPrefix prefix_zero prefix_succ prefix_coefficient_succ)
open GaussianRationalPolynomialBuffers (leftPad added added_lookup pad_tail)
open GaussianRationalPolynomialProduct (coefficient contribution contributionBody
  contribution_body_at contribution_inside contribution_outside)
open GaussianRationalLinearProduct (padded padded_inside padded_outside padded_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalCoefficientScaling (qmul_add)
open PrimeWindowTowerModelGeometric (advance stage table stage_zero
  stage_succ stage_length stage_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The cap -/

/-- The statement that the stored power `C^j` is the same for the caps `K` and `K'`. -/
def prefixCapLaw (C N K K' j : PTm n) : Fm PTm n :=
  le j K ⟶ le j K' ⟶ powerPrefix C N K j ≐ powerPrefix C N K' j

ipra_subst prefixCapLaw

/-- **The stored power `C^j` does not depend on the cap.** -/
theorem prefix_cap (C N K K' j : PTm n) (hK : Γ ⊢[PRAAx] le j K) (hK' : Γ ⊢[PRAAx] le j K') :
    Γ ⊢[PRAAx] powerPrefix C N K j ≐ powerPrefix C N K' j := by
  have all : Γ ⊢[PRAAx]
      .all (prefixCapLaw (Syn.shift C) (Syn.shift N) (Syn.shift K) (Syn.shift K') (var 0)) := by
    ipra_qfind (by trivial) [subst_prefixCapLaw]
    · exact .impI (.impI ((prefix_zero C N K).eqTrans (prefix_zero C N K').eqSymm))
    · refine .impI (.impI ?_)
      exact (prefix_succ _ _ _ _ Prf.hyp1).eqTrans
        ((GaussianPolynomialDeterminantTerms.product_congr
            (.impE (.impE Prf.hyp2 (le_trans (le_succ_self _) Prf.hyp1))
              (le_trans (le_succ_self _) Prf.hyp0))
            (.eqRefl _) (.eqRefl _) (.eqRefl _)).eqTrans
          (prefix_succ _ _ _ _ Prf.hyp0).eqSymm)
  have gate : Γ ⊢[PRAAx] prefixCapLaw C N K K' j := by
    simpa only [subst_prefixCapLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      all.allE j
  exact .impE (.impE gate hK) hK'

/-- One step of the geometric sum with the stored power read at another cap. -/
theorem advance_cap {C N K K' j Q Q' : PTm n} (hQ : Γ ⊢[PRAAx] Q ≐ Q')
    (hP : Γ ⊢[PRAAx] powerPrefix C N K (succ j) ≐ powerPrefix C N K' (succ j)) :
    Γ ⊢[PRAAx] advance C N K j Q ≐ advance C N K' j Q' := by
  show Γ ⊢[PRAAx] added (leftPad Q N) (powerPrefix C N K (succ j)) (succ (succ j*N)) ≐
    added (leftPad Q' N) (powerPrefix C N K' (succ j)) (succ (succ j*N))
  ipra_congr (added (leftPad (var 0) (var 1)) (var 2) (var 3) : PTm 4) with
    [hQ, .eqRefl N, hP, .eqRefl (succ (succ j*N))]

/-- The statement that the stage `j` is the same for the caps `K` and `K'`. -/
def stageCapLaw (C N K K' j : PTm n) : Fm PTm n :=
  le j K ⟶ le j K' ⟶ stage C N K j ≐ stage C N K' j

ipra_subst stageCapLaw

/-- **The stage `j` of the geometric sum does not depend on the cap.** -/
theorem stage_cap (C N K K' j : PTm n) (hK : Γ ⊢[PRAAx] le j K) (hK' : Γ ⊢[PRAAx] le j K') :
    Γ ⊢[PRAAx] stage C N K j ≐ stage C N K' j := by
  have all : Γ ⊢[PRAAx]
      .all (stageCapLaw (Syn.shift C) (Syn.shift N) (Syn.shift K) (Syn.shift K') (var 0)) := by
    ipra_qfind (by trivial) [subst_stageCapLaw]
    · exact .impI (.impI ((stage_zero C N K).eqTrans (stage_zero C N K').eqSymm))
    · refine .impI (.impI ?_)
      exact (stage_succ _ _ _ _).eqTrans
        ((advance_cap
            (.impE (.impE Prf.hyp2 (le_trans (le_succ_self _) Prf.hyp1))
              (le_trans (le_succ_self _) Prf.hyp0))
            (prefix_cap _ _ _ _ _ Prf.hyp1 Prf.hyp0)).eqTrans
          (stage_succ _ _ _ _).eqSymm)
  have gate : Γ ⊢[PRAAx] stageCapLaw C N K K' j := by
    simpa only [subst_stageCapLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      all.allE j
  exact .impE (.impE gate hK) hK'

/-! ### The entries of a stage of the sum of a linear table -/

/-- `(j + 1) − e = 1 + (j − e)` for `e ≤ j`. -/
theorem index_succ (j e : PTm n) (he : Γ ⊢[PRAAx] le e j) :
    Γ ⊢[PRAAx] monus (succ j) e ≐ one + monus j e := by
  have he' : Γ ⊢[PRAAx] le e (succ j) := le_trans he (le_succ_self j)
  ipra_lc natEq (eq_add_of_le he) - natEq (eq_add_of_le he')

/-- For a linear table and `e ≤ j`, the coefficient of the exponent `e` of the stage `j + 1` is
that of the stage `j` plus that of the stored power `C^(j+1)`. -/
theorem stage_entry_succ (C K j e : PTm n) (he : Γ ⊢[PRAAx] le e j) :
    Γ ⊢[PRAAx] entry (stage C one K (succ j)) (monus (succ j) e) ≐
      qadd (entry (stage C one K j) (monus j e))
        (entry (powerPrefix C one K (succ j)) (monus (succ j) e)) := by
  have hlt : Γ ⊢[PRAAx] lt (monus (succ j) e) (succ (succ j*one)) :=
    Common.lt_succ_of_le
      (le_congr (.eqRefl _) (Common.mul_one_right' _) (Common.monus_le_self _ _))
  have hin : Γ ⊢[PRAAx] lt (monus j e) (length (stage C one K j)) :=
    lt_congr (.eqRefl _)
      ((stage_length C one K j).eqTrans (congrSucc (Common.mul_one_right j))).eqSymm
      (Common.lt_succ_of_le (Common.monus_le_self _ _))
  exact (entry_congr (stage_succ C one K j) (.eqRefl _)).eqTrans
    ((added_lookup _ _ _ _ hlt).eqTrans
      (qadd_congr ((entry_congr (.eqRefl _) (index_succ j e he)).eqTrans (pad_tail _ one _ hin))
        (.eqRefl _)))

/-! ### A scalar that annihilates every term of a convolution -/

/-- `u·(P_i·Q_(k−i)) = 0` for every index `i < T` of the convolution. -/
def annihilated (u P Q M k T : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift T) ⟶
    qmul (Syn.shift u)
      (contribution (Syn.shift P) (Syn.shift Q) (Syn.shift M) (Syn.shift k) (var 0)) ≐ qzero)

ipra_subst annihilated [Syn.subst_shift, Syn.shift_subst]

theorem annihilated_at (u P Q M k T i : PTm n) (h : Γ ⊢[PRAAx] annihilated u P Q M k T)
    (hi : Γ ⊢[PRAAx] lt i T) : Γ ⊢[PRAAx] qmul u (contribution P Q M k i) ≐ qzero := by
  ipra_elim h at i with [hi] using [annihilated]

/-- **`u` times a coefficient of a product is zero if `u` times every term of its convolution
is.** -/
theorem scaled_coefficient_zero (u P Q M T k : PTm n)
    (h : Γ ⊢[PRAAx] annihilated u P Q M k T) :
    Γ ⊢[PRAAx] qmul u (coefficient P Q M T k) ≐ qzero := by
  refine (GaussianRationalFiniteSum.sum_multiply contributionBody u T
      (GaussianRationalPolynomialProduct.data P Q M k)).eqSymm.eqTrans
    (GaussianRationalMatrixFiniteSums.sum_zero_of_terms _ _ _ ?_)
  unfold GaussianRationalMatrixFiniteSums.zeroTerms
  ipra_enter [hi] with [h] using [subst_annihilated, GaussianRationalPolynomialProduct.subst_data,
    subst_pairT]
  exact (GaussianRationalFiniteSum.multiply_body_at contributionBody _ (var 0) _).eqTrans
    ((qmul_congr (.eqRefl _) (contribution_body_at _ _ _ _ (var 0))).eqTrans
      (annihilated_at _ _ _ _ _ _ (var 0) h hi))

theorem scaled_left (u p x : PTm n) (h : Γ ⊢[PRAAx] qmul u p ≐ qzero) :
    Γ ⊢[PRAAx] qmul u (qmul p x) ≐ qzero :=
  (qmul_associative u p x).eqSymm.eqTrans ((qmul_congr h (.eqRefl x)).eqTrans (qmul_zero_left x))

theorem scaled_right (u p x : PTm n) (h : Γ ⊢[PRAAx] qmul u x ≐ qzero) :
    Γ ⊢[PRAAx] qmul u (qmul p x) ≐ qzero :=
  (qmul_congr (.eqRefl u) (qmul_commutative p x)).eqTrans (scaled_left u x p h)

/-! ### The powers of a linear table whose constant coefficient is annihilated -/

/-- `u·C_(t−i) = 0` for `i < t`, the linear table `C` read with zeros beyond its two entries. -/
theorem scaled_padded_zero (u C t i : PTm n) (hu : Γ ⊢[PRAAx] qmul u (entry C one) ≐ qzero)
    (hit : Γ ⊢[PRAAx] lt i t) :
    Γ ⊢[PRAAx] qmul u (padded C (succ one) (monus t i)) ≐ qzero := by
  have hd : Γ ⊢[PRAAx] monus t i ≐ succ (monus t (succ i)) := by
    ipra_lc natEq (eq_add_of_le hit) - natEq (eq_add_of_le (le_of_lt hit))
  refine .orE (zero_or_succ (monus t (succ i))) ?_ ?_
  · have hone : ((monus t (succ i) ≐ zero) :: Γ) ⊢[PRAAx] monus t i ≐ one :=
      hd.wk.eqTrans (congrSucc Prf.hyp0)
    exact (qmul_congr (.eqRefl u)
      ((padded_congr (.eqRefl C) (.eqRefl _) hone).eqTrans
        (padded_inside C (succ one) one (Common.lt_succ_of_le (le_refl one))))).eqTrans hu.wk
  · have htwo : ((monus t (succ i) ≐ succ (pred (monus t (succ i)))) :: Γ) ⊢[PRAAx]
        le (succ one) (monus t i) :=
      le_of_eq_add (d := pred (monus t (succ i)))
        (hd.wk.eqTrans ((congrSucc Prf.hyp0).eqTrans (by ipra_ring)))
    exact (qmul_congr (.eqRefl u) (padded_outside C (succ one) _ htwo)).eqTrans
      (qmul_zero_right u)

/-- One term of the convolution of `P` with the linear table `C`, times `u`: zero if `u·C_1 = 0`
and `u·P_t = 0` at the index `t` of the coefficient. -/
theorem scaled_contribution_zero (u C P t i : PTm n)
    (hu : Γ ⊢[PRAAx] qmul u (entry C one) ≐ qzero)
    (ih : Γ ⊢[PRAAx] le t i ⟶ le i t ⟶ qmul u (entry P i) ≐ qzero) :
    Γ ⊢[PRAAx] qmul u (contribution P C one t i) ≐ qzero := by
  refine .orE (lt_or_le t i) ?_ ?_
  · exact (qmul_congr (.eqRefl u) (contribution_outside P C one t i Prf.hyp0)).eqTrans
      (qmul_zero_right u)
  · refine .orE (lt_or_le i t) ?_ ?_
    · exact (qmul_congr (.eqRefl u) (contribution_inside P C one t i Prf.hyp1)).eqTrans
        (scaled_right u _ _ (scaled_padded_zero u C t i hu.wk.wk Prf.hyp0))
    · exact (qmul_congr (.eqRefl u) (contribution_inside P C one t i Prf.hyp1)).eqTrans
        (scaled_left u _ _ (.impE (.impE ih.wk.wk Prf.hyp0) Prf.hyp1))

/-- The step of `power_lower_zero`. -/
theorem power_step (u C K t m : PTm n) (hu : Γ ⊢[PRAAx] qmul u (entry C one) ≐ qzero)
    (hm : Γ ⊢[PRAAx] lt m K) (ht : Γ ⊢[PRAAx] le t (succ m))
    (ih : Γ ⊢[PRAAx] le t m ⟶ qmul u (entry (powerPrefix C one K m) t) ≐ qzero) :
    Γ ⊢[PRAAx] qmul u (entry (powerPrefix C one K (succ m)) t) ≐ qzero := by
  refine (qmul_congr (.eqRefl u) (prefix_coefficient_succ C one K m t hm
      (le_congr (.eqRefl _) (Common.mul_one_right' _) ht))).eqTrans
    (scaled_coefficient_zero u _ C one _ t ?_)
  unfold annihilated
  ipra_enter [hi] with [hu, ih] using [GaussianRationalPolynomialPowers.subst_prefix]
  exact scaled_contribution_zero _ _ _ _ (var 0) hu
    (.impI (.impI
      ((qmul_congr (.eqRefl _) (entry_congr (.eqRefl _) (le_antisymm Prf.hyp0 Prf.hyp1))).eqTrans
        (.impE ih.wk.wk (le_trans Prf.hyp1
          (le_congr (.eqRefl _) (Common.mul_one_right _) (Order.le_of_lt_succ hi)).wk.wk)))))

/-- The statement of `power_lower_zero` at the exponent `m`. -/
def powerLaw (u C K t m : PTm n) : Fm PTm n :=
  qmul u (entry C one) ≐ qzero ⟶ le m K ⟶ le one t ⟶ le t m ⟶
    qmul u (entry (powerPrefix C one K m) t) ≐ qzero

ipra_subst powerLaw

/-- **If `u·C_1 = 0` for the constant coefficient of a linear table `C`, then `u` times every
coefficient of `C^m` except the leading one is zero.** -/
theorem power_lower_zero (u C K t m : PTm n) (hu : Γ ⊢[PRAAx] qmul u (entry C one) ≐ qzero)
    (hm : Γ ⊢[PRAAx] le m K) (h1 : Γ ⊢[PRAAx] le one t) (ht : Γ ⊢[PRAAx] le t m) :
    Γ ⊢[PRAAx] qmul u (entry (powerPrefix C one K m) t) ≐ qzero := by
  have all : Γ ⊢[PRAAx]
      .all (powerLaw (Syn.shift u) (Syn.shift C) (Syn.shift K) (Syn.shift t) (var 0)) := by
    ipra_qfind (by trivial) [subst_powerLaw]
    · exact .impI (.impI (.impI (.impI (lt_irrefl zero _ (le_trans Prf.hyp1 Prf.hyp0)))))
    · refine .impI (.impI (.impI (.impI ?_)))
      exact power_step _ _ _ _ _ Prf.hyp3 Prf.hyp2 Prf.hyp0
        (.impE (.impE (.impE Prf.hyp3.wk Prf.hyp3) (le_trans (le_succ_self _) Prf.hyp2)) Prf.hyp1)
  have gate : Γ ⊢[PRAAx] powerLaw u C K t m := by
    simpa only [subst_powerLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      all.allE m
  exact .impE (.impE (.impE (.impE gate hu) hm) h1) ht

/-! ### The scaled low coefficients of the stages -/

/-- **One more term of the sum does not change `u` times the coefficient of an exponent
`e ≤ j`.** -/
theorem scaled_stage_succ (u C K j e : PTm n) (hu : Γ ⊢[PRAAx] qmul u (entry C one) ≐ qzero)
    (hj : Γ ⊢[PRAAx] lt j K) (he : Γ ⊢[PRAAx] le e j) :
    Γ ⊢[PRAAx] qmul u (entry (stage C one K (succ j)) (monus (succ j) e)) ≐
      qmul u (entry (stage C one K j) (monus j e)) :=
  (qmul_congr (.eqRefl u) (stage_entry_succ C K j e he)).eqTrans
    ((qmul_add u _ _).eqTrans
      ((qadd_congr (.eqRefl _)
          (power_lower_zero u C K (monus (succ j) e) (succ j) hu hj
            (le_of_eq_add (d := monus j e) (index_succ j e he))
            (Common.monus_le_self _ _))).eqTrans
        (GaussianReciprocalHorner.qadd_zero_right _ (qmul_canonical _ _))))

/-- The step of `scaled_stage_low`. -/
theorem scaled_stage_offset (u C K J e i X : PTm n)
    (hu : Γ ⊢[PRAAx] qmul u (entry C one) ≐ qzero) (he : Γ ⊢[PRAAx] le e J)
    (hK : Γ ⊢[PRAAx] le (J+succ i) K)
    (ih : Γ ⊢[PRAAx] le (J+i) K ⟶ qmul u (entry (stage C one K (J+i)) (monus (J+i) e)) ≐ X) :
    Γ ⊢[PRAAx] qmul u (entry (stage C one K (J+succ i)) (monus (J+succ i) e)) ≐ X := by
  have hs : Γ ⊢[PRAAx] J+succ i ≐ succ (J+i) := by ipra_ring
  have hlt : Γ ⊢[PRAAx] lt (J+i) K := le_congr hs (.eqRefl K) hK
  exact (qmul_congr (.eqRefl u)
      (entry_congr (stage_congr (.eqRefl C) (.eqRefl one) (.eqRefl K) hs)
        (congrMonus hs (.eqRefl e)))).eqTrans
    ((scaled_stage_succ u C K (J+i) e hu hlt (le_trans he (le_add_right J i))).eqTrans
      (.impE ih (le_of_lt hlt)))

/-- The statement of `scaled_stage_low` at the offset `i`. -/
def stageLaw (u C K J e i : PTm n) : Fm PTm n :=
  qmul u (entry C one) ≐ qzero ⟶ le e J ⟶ le (J+i) K ⟶
    qmul u (entry (stage C one K (J+i)) (monus (J+i) e)) ≐
      qmul u (entry (stage C one K J) (monus J e))

ipra_subst stageLaw

/-- **`u` times the coefficient of the exponent `e ≤ J` is the same in every stage from `J` on**,
if `u·C_1 = 0`. -/
theorem scaled_stage_low (u C K J e i : PTm n) (hu : Γ ⊢[PRAAx] qmul u (entry C one) ≐ qzero)
    (he : Γ ⊢[PRAAx] le e J) (hK : Γ ⊢[PRAAx] le (J+i) K) :
    Γ ⊢[PRAAx] qmul u (entry (stage C one K (J+i)) (monus (J+i) e)) ≐
      qmul u (entry (stage C one K J) (monus J e)) := by
  have all : Γ ⊢[PRAAx] .all (stageLaw (Syn.shift u) (Syn.shift C) (Syn.shift K) (Syn.shift J)
      (Syn.shift e) (var 0)) := by
    ipra_qfind (by trivial) [subst_stageLaw]
    · exact .impI (.impI (.impI (qmul_congr (.eqRefl u)
        (entry_congr (stage_congr (.eqRefl C) (.eqRefl one) (.eqRefl K) (add_zero J))
          (congrMonus (add_zero J) (.eqRefl e))))))
    · refine .impI (.impI (.impI ?_))
      exact scaled_stage_offset _ _ _ _ _ _ _ Prf.hyp2 Prf.hyp1 Prf.hyp0
        (.impE (.impE Prf.hyp3 Prf.hyp2) Prf.hyp1)
  have gate : Γ ⊢[PRAAx] stageLaw u C K J e i := by
    simpa only [subst_stageLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      all.allE i
  exact .impE (.impE (.impE gate hu) he) hK

/-- **`u` times the coefficient of the exponent `e ≤ J` of the geometric sum of a linear table
does not depend on the cap `d ≥ J`**, if `u·C_1 = 0`. -/
theorem scaled_table_low (u C d J e : PTm n) (hu : Γ ⊢[PRAAx] qmul u (entry C one) ≐ qzero)
    (hJ : Γ ⊢[PRAAx] le J d) (he : Γ ⊢[PRAAx] le e J) :
    Γ ⊢[PRAAx] qmul u (entry (table C one d) (monus d e)) ≐
      qmul u (entry (table C one J) (monus J e)) := by
  have hd : Γ ⊢[PRAAx] d ≐ J+monus d J := eq_add_of_le hJ
  have first : Γ ⊢[PRAAx] qmul u (entry (stage C one d d) (monus d e)) ≐
      qmul u (entry (stage C one d (J+monus d J)) (monus (J+monus d J) e)) :=
    qmul_congr (.eqRefl u)
      (entry_congr (stage_congr (.eqRefl C) (.eqRefl one) (.eqRefl d) hd)
        (congrMonus hd (.eqRefl e)))
  have last : Γ ⊢[PRAAx] qmul u (entry (stage C one d J) (monus J e)) ≐
      qmul u (entry (stage C one J J) (monus J e)) :=
    qmul_congr (.eqRefl u) (entry_congr (stage_cap C one d J J hJ (le_refl J)) (.eqRefl _))
  exact first.eqTrans
    ((scaled_stage_low u C d J e (monus d J) hu he (le_congr hd (.eqRefl d) (le_refl d))).eqTrans
      last)

#print axioms prefix_cap
#print axioms stage_cap
#print axioms power_lower_zero
#print axioms scaled_table_low

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleJetGeometric
