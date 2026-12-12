import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossScalar

/-! A second polynomial Bézout identity pays the lower margins at
all sampled embeddings. Its cofactors and the approximation charge
determine the margin before the solver chooses its precision. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive bounded_radius_mono_den bounded_radius_mono_one)
open GaussianExactMonicSampleSeparation (sourceRadius subst_sourceRadius)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (evaluate qadd qmul subst_evaluate subst_qmul subst_qadd)
open GaussianRationalLowerBounds (lower)
open GaussianRationalLowerOrder (lower_mono)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSyntheticDivision (qone subst_qone)
open GaussianRationalVariableHornerBudget (size subst_size)
open GaussianReconstructedDerivativeBezout (derivative_floor_from_bezout)
open GaussianScalarListedDiagonal (listBody)
open RationalMonicEmbeddingDiagonal (sampledValues sampled_value_at subst_sampledValues)
open RationalMonicEmbeddingUniformResidual (rootRows root_row_at subst_rootRows)
open RationalMonicExactEmbeddingCap (polynomial subst_polynomial residualNumerator subst_residualNumerator
  actual_root_rows stage_payments)
open TerminalCrossEmbeddings (observations paid)
open TerminalCrossEntries (allowance)
open TerminalCrossLower (floors)
open TerminalCrossRemainder (coefficients horner)

namespace TerminalCrossCoprime

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "length" => Foundations.SequenceComposition.length

def identity (C G U V : PTm n) : Fm PTm n := .all
  (qadd (qmul (evaluate (Syn.shift U) (var 0)) (evaluate (Syn.shift C) (var 0)))
    (qmul (evaluate (Syn.shift V) (var 0)) (evaluate (Syn.shift G) (var 0))) ≐ qone)

def cap (C R : PTm n) := one+size C R (length C)

def budget (F m U V K : PTm n) :=
  let R := sourceRadius (polynomial F m)
  let H := cap V R
  (one+one)*(two*H)+two*(H*K+residualNumerator F m*cap U R)

ipra_subst identity [Syn.subst_shift,Syn.shift_subst,subst_evaluate,subst_qmul,subst_qadd,subst_qone]
ipra_subst cap [subst_size,Foundations.SequenceComposition.subst_length]
ipra_subst budget [subst_cap,subst_sourceRadius,subst_polynomial,subst_residualNumerator]

theorem positive (F m U V K : PTm n) : Γ ⊢[PRAAx] le one (budget F m U V K) := by
  exact le_trans (Common.one_le_mul _ _ (le_add_right _ _) (Common.one_le_mul _ _ Common.one_le_two (le_add_right _ _))) (le_add_right _ _)

theorem enough (m B K D : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] le (K*B+two*pw B m) D) : Γ ⊢[PRAAx] le B D := by
  have hpow : Γ ⊢[PRAAx] le B (pw B m) :=
    le_congr (Common.pw_one _) (.eqRefl _) (GaussianFactorBudget.power_monotone_length _ _ _ hB hm)
  exact le_trans hpow (le_trans (le_congr (one_mul _) (.eqRefl _)
    (mul_le_mul_right _ Common.one_le_two)) (le_trans (le_add_left _ _) h))

theorem point (F m G U V K w z t : PTm n)
    (bezout : Γ ⊢[PRAAx] identity (polynomial F m) G U V)
    (hw : Γ ⊢[PRAAx] bounded w (sourceRadius (polynomial F m)) one)
    (root : Γ ⊢[PRAAx] bounded (evaluate (polynomial F m) w) (residualNumerator F m) (unit t))
    (near : Γ ⊢[PRAAx] distanceBounded (evaluate G w) z K (unit t))
    (pay : Γ ⊢[PRAAx] le (budget F m U V K) (unit t)) :
    Γ ⊢[PRAAx] lower z (one+one) (budget F m U V K) := by
  let R := sourceRadius (polynomial F m)
  let H := cap V R
  have hH : Γ ⊢[PRAAx] le one H := le_add_right _ _
  have eq : Γ ⊢[PRAAx] qadd (qmul (evaluate U w) (evaluate (polynomial F m) w))
      (qmul (evaluate V w) (evaluate G w)) ≐ qone := by
    unfold identity at bezout
    ipra_elim bezout at w using [subst_qadd,subst_qmul,subst_evaluate,subst_qone]
  have low := derivative_floor_from_bezout _ _ _ _ z (cap U R) H _ K (unit t) (unit_positive t) hH
    (bounded_radius_mono_one (le_add_left _ _) (horner U R w hw))
    (bounded_radius_mono_one (le_add_left _ _) (horner V R w hw)) root
    (distance_symmetric _ _ _ _ (unit_positive t) near) eq (le_trans (le_add_left _ _) pay)
  exact lower_mono z one (two*H) _ _ (Common.one_le_mul _ _ Common.one_le_two hH)
    (positive _ _ _ _ _) (le_congr (.eqRefl _) (one_mul _).eqSymm (le_add_right _ _)) low

theorem all (F m G U V K X D T c b N k t : PTm n)
    (bezout : Γ ⊢[PRAAx] identity (polynomial F m) (coefficients G m) U V)
    (ht : Γ ⊢[PRAAx] le (unit t) D)
    (roots : Γ ⊢[PRAAx] rootRows F m X (sourceRadius (polynomial F m)) (residualNumerator F m) D)
    (near : Γ ⊢[PRAAx] observations T c b N k m (sampledValues G m X) t K)
    (pay : Γ ⊢[PRAAx] le (budget F m U V K) (unit t)) :
    Γ ⊢[PRAAx] floors T c b N k m (budget F m U V K) := by
  unfold floors
  ipra_enter [hi] with [bezout,ht,roots,pay] using [subst_identity,TerminalCrossEntries.subst_coefficients,
    subst_unit,subst_rootRows,subst_sourceRadius,subst_polynomial,subst_residualNumerator,subst_budget]
  ipra_scope i sh Δ shifting [F,m,G,U,V,K,X,t]
  have row := root_row_at _ _ _ _ _ _ _ roots hi
  have dist := near.allOpen.wk.impE hi
  simp only [inst2,listBody,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Syn.shift,subst_sampledValues] at dist
  exact point F' m' (coefficients G' m') U' V' K' (entry X' i) _ t' bezout row.andE₁
    (bounded_radius_mono_den (unit_positive t') ht row.andE₂)
    (distance_congr (sampled_value_at G' m' X' i hi) (.eqRefl _) (.eqRefl _) (.eqRefl _) dist) pay

end TerminalCrossCoprime

namespace TerminalOrbitCeiling.Data

open TerminalCrossCoprime (budget enough)

variable {Γ : List (Fm PTm 1)} (z : Data)

def margin (U V K : PTm 1) := budget z.F z.degree U V K

theorem floors_of_coprime (P Q U V K T c b N k : PTm 1)
    (hm : Γ ⊢[PRAAx] le one z.degree)
    (bezout : Γ ⊢[PRAAx] TerminalCrossCoprime.identity (polynomial z.F z.degree)
      (coefficients z.G z.degree) U V)
    (near : Γ ⊢[PRAAx] z.comparisons P Q (z.margin U V K) K T c b N k) :
    Γ ⊢[PRAAx] floors T c b N k z.degree (z.margin U V K) := by
  let B := z.margin U V K
  let t := z.sampleClock B K
  have pay := stage_payments (Γ := Γ) z.F z.G P Q z.degree z.top z.bottom K t
  have room := paid (Γ := Γ) z.F z.G z.degree z.top z.bottom B K
  exact TerminalCrossCoprime.all z.F z.degree z.G U V K _ _ T c b N k t bezout
    (allowance z.F z.G P Q z.degree z.top z.bottom K t) (actual_root_rows _ _ _ hm pay.andE₁) near
    (enough _ _ _ _ hm (TerminalCrossCoprime.positive _ _ _ _ _) room)

#print axioms TerminalCrossCoprime.point
#print axioms floors_of_coprime

end TerminalOrbitCeiling.Data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
