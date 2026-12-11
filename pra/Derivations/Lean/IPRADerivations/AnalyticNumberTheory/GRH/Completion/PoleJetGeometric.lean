import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelGermPole
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.Core.InductTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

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
open GaussianRationalHorner (qzero qadd qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPolynomialPowers (powerPrefix prefix_zero prefix_succ prefix_coefficient_succ)
open GaussianRationalPolynomialBuffers (leftPad added added_lookup pad_tail)
open GaussianRationalPolynomialProduct (coefficient contribution
  contribution_body_at contribution_inside contribution_outside)
open GaussianRationalLinearProduct (padded padded_inside padded_outside)
open PrimeWindowTowerModelGeometric (advance stage table stage_zero
  stage_succ stage_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The cap -/

/-- The statement that the stored power `C^j` is the same for the caps `K` and `K'`. -/
def prefixCapLaw (C N K K' j : PTm n) : Fm PTm n :=
  le j K ⟶ le j K' ⟶ powerPrefix C N K j ≐ powerPrefix C N K' j

ipra_subst prefixCapLaw

/-- **The stored power `C^j` does not depend on the cap.** -/
theorem prefix_cap (C N K K' j : PTm n) (hK : Γ ⊢[PRAAx] le j K) (hK' : Γ ⊢[PRAAx] le j K') :
    Γ ⊢[PRAAx] powerPrefix C N K j ≐ powerPrefix C N K' j := by
  suffices h : Γ ⊢[PRAAx] prefixCapLaw C N K K' j from (h.impE hK).impE hK'
  unfold prefixCapLaw
  ipra_induct j
  · exact .impI (.impI ((prefix_zero C N K).eqTrans (prefix_zero C N K').eqSymm))
  · ipra_step [ih]
    ipra_enter [h1, h2] with [ih]
    exact (prefix_succ _ _ _ _ h1).eqTrans
      ((GaussianPolynomialDeterminantTerms.product_congr
          ((ih.impE (by ipra_le!)).impE (by ipra_le!))
          (.eqRefl _) (.eqRefl _) (.eqRefl _)).eqTrans
        (prefix_succ _ _ _ _ h2).eqSymm)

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
  suffices h : Γ ⊢[PRAAx] stageCapLaw C N K K' j from (h.impE hK).impE hK'
  unfold stageCapLaw
  ipra_induct j
  · exact .impI (.impI ((stage_zero C N K).eqTrans (stage_zero C N K').eqSymm))
  · ipra_step [ih]
    ipra_enter [h1, h2] with [ih]
    exact (stage_succ _ _ _ _).eqTrans
      ((advance_cap ((ih.impE (by ipra_le!)).impE (by ipra_le!))
        (prefix_cap _ _ _ _ _ h1 h2)).eqTrans
        (stage_succ _ _ _ _).eqSymm)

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
  have hlt : Γ ⊢[PRAAx] lt (monus (succ j) e) (succ (succ j*one)) := by
    ipra_le! with [Common.monus_le_self (succ j) e]
  have hin : Γ ⊢[PRAAx] lt (monus j e) (length (stage C one K j)) := by
    ipra_rw [stage_length]
    ipra_le! with [Common.monus_le_self j e]
  ipra_rw [stage_succ, added_lookup _ _ _ _ hlt, index_succ j e he, pad_tail _ one _ hin]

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
  ipra_qsum_zero [hi] with [h] using [coefficient]
  ipra_rw [contribution_body_at]
  exact annihilated_at _ _ _ _ _ _ (var 0) h hi

theorem scaled_left (u p x : PTm n) (h : Γ ⊢[PRAAx] qmul u p ≐ qzero) :
    Γ ⊢[PRAAx] qmul u (qmul p x) ≐ qzero := by
  ipra_gauss_eq with [h]

theorem scaled_right (u p x : PTm n) (h : Γ ⊢[PRAAx] qmul u x ≐ qzero) :
    Γ ⊢[PRAAx] qmul u (qmul p x) ≐ qzero := by
  ipra_gauss_eq with [h]

/-! ### The powers of a linear table whose constant coefficient is annihilated -/

/-- `u·C_(t−i) = 0` for `i < t`, the linear table `C` read with zeros beyond its two entries. -/
theorem scaled_padded_zero (u C t i : PTm n) (hu : Γ ⊢[PRAAx] qmul u (entry C one) ≐ qzero)
    (hit : Γ ⊢[PRAAx] lt i t) :
    Γ ⊢[PRAAx] qmul u (padded C (succ one) (monus t i)) ≐ qzero := by
  have hd : Γ ⊢[PRAAx] monus t i ≐ succ (monus t (succ i)) := by
    ipra_lc natEq (eq_add_of_le hit) - natEq (eq_add_of_le (le_of_lt hit))
  ipra_cases zero_or_succ (monus t (succ i)) as [h0, hs] with [hu, hd]
  · ipra_rw [hd, h0]
    ipra_rw [padded_inside C (succ one) (succ zero) (Common.lt_succ_of_le (le_refl _))]
    exact hu
  · ipra_rw [hd, hs]
    refine (qmul_congr (.eqRefl u) (padded_outside C (succ one) _ ?_)).eqTrans ?_
    · ipra_le!
    · ipra_gauss_eq

/-- One term of the convolution of `P` with the linear table `C`, times `u`: zero if `u·C_1 = 0`
and `u·P_t = 0` at the index `t` of the coefficient. -/
theorem scaled_contribution_zero (u C P t i : PTm n)
    (hu : Γ ⊢[PRAAx] qmul u (entry C one) ≐ qzero)
    (ih : Γ ⊢[PRAAx] le t i ⟶ le i t ⟶ qmul u (entry P i) ≐ qzero) :
    Γ ⊢[PRAAx] qmul u (contribution P C one t i) ≐ qzero := by
  ipra_cases lt_or_le t i as [h1, h2] with [hu, ih]
  · ipra_rw [contribution_outside P C one t i h1]
    ipra_gauss_eq
  · ipra_rw [contribution_inside P C one t i h2]
    ipra_cases lt_or_le i t as [h3, h4] with [hu, ih, h2]
    · exact scaled_right u _ _ (scaled_padded_zero u C t i hu h3)
    · exact scaled_left u _ _ ((ih.impE h4).impE h2)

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
  suffices h : Γ ⊢[PRAAx] powerLaw u C K t m from (((h.impE hu).impE hm).impE h1).impE ht
  unfold powerLaw
  ipra_induct m
  · ipra_enter [_hu, _hK, h1', ht']
    exact lt_irrefl zero _ (le_trans h1' ht')
  · ipra_step [ih]
    ipra_enter [hu', hK', h1', ht'] with [ih]
    exact power_step _ _ _ _ _ hu' hK' ht' (((ih.impE hu').impE (by ipra_le!)).impE h1')

/-! ### The scaled low coefficients of the stages -/

/-- **One more term of the sum does not change `u` times the coefficient of an exponent
`e ≤ j`.** -/
theorem scaled_stage_succ (u C K j e : PTm n) (hu : Γ ⊢[PRAAx] qmul u (entry C one) ≐ qzero)
    (hj : Γ ⊢[PRAAx] lt j K) (he : Γ ⊢[PRAAx] le e j) :
    Γ ⊢[PRAAx] qmul u (entry (stage C one K (succ j)) (monus (succ j) e)) ≐
      qmul u (entry (stage C one K j) (monus j e)) := by
  ipra_rw [stage_entry_succ C K j e he]
  have hz := power_lower_zero u C K (monus (succ j) e) (succ j) hu hj
    (le_of_eq_add (d := monus j e) (index_succ j e he)) (Common.monus_le_self _ _)
  ipra_gauss_eq with [hz]

/-- The step of `scaled_stage_low`. -/
theorem scaled_stage_offset (u C K J e i X : PTm n)
    (hu : Γ ⊢[PRAAx] qmul u (entry C one) ≐ qzero) (he : Γ ⊢[PRAAx] le e J)
    (hK : Γ ⊢[PRAAx] le (J+succ i) K)
    (ih : Γ ⊢[PRAAx] le (J+i) K ⟶ qmul u (entry (stage C one K (J+i)) (monus (J+i) e)) ≐ X) :
    Γ ⊢[PRAAx] qmul u (entry (stage C one K (J+succ i)) (monus (J+succ i) e)) ≐ X := by
  have hs : Γ ⊢[PRAAx] J+succ i ≐ succ (J+i) := by ipra_ring
  have hlt : Γ ⊢[PRAAx] lt (J+i) K := by ipra_le!
  ipra_rw [hs, scaled_stage_succ u C K (J+i) e hu hlt (by ipra_le!)]
  exact ih.impE (by ipra_le!)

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
  suffices h : Γ ⊢[PRAAx] stageLaw u C K J e i from ((h.impE hu).impE he).impE hK
  unfold stageLaw
  ipra_induct i
  · ipra_enter [_hu, _he, _hK]
    ipra_rw [add_zero]
  · ipra_step [ih]
    ipra_enter [hu', he', hK'] with [ih]
    exact scaled_stage_offset _ _ _ _ _ _ _ hu' he' hK' ((ih.impE hu').impE he')

/-- **`u` times the coefficient of the exponent `e ≤ J` of the geometric sum of a linear table
does not depend on the cap `d ≥ J`**, if `u·C_1 = 0`. -/
theorem scaled_table_low (u C d J e : PTm n) (hu : Γ ⊢[PRAAx] qmul u (entry C one) ≐ qzero)
    (hJ : Γ ⊢[PRAAx] le J d) (he : Γ ⊢[PRAAx] le e J) :
    Γ ⊢[PRAAx] qmul u (entry (table C one d) (monus d e)) ≐
      qmul u (entry (table C one J) (monus J e)) := by
  have hd : Γ ⊢[PRAAx] d ≐ J+monus d J := eq_add_of_le hJ
  have hlow := scaled_stage_low u C d J e (monus d J) hu he (by ipra_le!)
  have hcap := stage_cap C one d J J hJ (le_refl J)
  unfold table
  ipra_rw [← hcap, ← hlow]
  ipra_rw* [← hd]

#print axioms prefix_cap
#print axioms stage_cap
#print axioms power_lower_zero
#print axioms scaled_table_low

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleJetGeometric
