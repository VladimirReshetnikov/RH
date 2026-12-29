import IPRADerivations.Foundations.MixedColumnValuationBudgets
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.PrescribedScalarCertificates
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedMixedColumns
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedGraph
import IPRADerivations.Analysis.Polynomials.Products.RationalSignedWeights

/-! # Mixed right-changed and auxiliary-cleared polynomial table certificates

Zero-`GRH` module at arbitrary arity `n` extending
`PrescribedScalarCertificates` with mixed-column polynomial tables
`RationalMixedColumns.mixed A B X h r k d` (degree bound `d + d`):
1. Expresses tail valuation floors purely via `RationalWeightedLocal.fits`
   (`fitsTailRow`, `fitsTail`) and converts `fitsTail` + `fits` on `X` at `-w`
   into `RationalIntegralColumns.auxiliary` via `reciprocal (ratio p w.pos w.neg)`.
2. Packages `mixedFitsGramChecks` (with explicit `integralRect` checks on
   `B_P, B_Q`) and `mixedGraphGramChecks` (fixing `B_P = S W_P L_P r`,
   `B_Q = S W_Q L_Q r`, discharging `integralRect` automatically via
   `RationalGraphColumns.spec`).
3. Bridges directly into `CorrectedGramData.withMixedTables`,
   `CorrectedGramData.withGraphMixedTables`, prescribed scalars, and exact-fee
   `S = one` cancellation.

Structured into two namespaces matching Waves 25–37:
1. `LeanProofs.IPRA.Analysis.MixedTableColumnCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (5 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.MixedTableColumnCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.FactorizedFinitePlaceCertificates
  (gramException gramNetExponent)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms
  (cell subst_cell)
open _root_.LeanProofs.IPRA.Analysis.RationalDivision
  (multiply_reciprocal_right reciprocal)
open _root_.LeanProofs.IPRA.Analysis.RationalGramDenominators (total)
open _root_.LeanProofs.IPRA.Analysis.RationalGraphColumns
  (S spec subst_S weighted_change_right weighted_graph)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integral_of_integer)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralBuffers (coefficients)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralColumns
  (auxiliary auxiliary_of_weights subst_weightedTail weightedTail)
open _root_.LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (integralRect subst_integralRect)
open _root_.LeanProofs.IPRA.Analysis.RationalMixedColumns
  (mixed mixed_columns subst_mixed)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (ratio value_ratio)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedGram (columns)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedGramPrice (test)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal
  (coefficients_iff_exponent fits fits_mono reciprocal_value subst_fits)
open _root_.LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates
  (columnShiftGramChecks columnShiftProbe columnShiftRow)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem shift_subst_zt {m : ℕ} (σ : Fin n → PTm m) (u : ZT n) :
    (u.subst (fun j => var j.succ)).subst (up σ) =
      (u.subst σ).subst (fun j => var j.succ) := by
  cases u with
  | mk p q =>
    simp only [ZT.subst, ZT.mk.injEq]
    exact ⟨(Syn.subst_shift (up σ) p).trans (Syn.shift_subst σ p).symm,
           (Syn.subst_shift (up σ) q).trans (Syn.shift_subst σ q).symm⟩

@[simp] private theorem inst_shift_zt {k : ℕ} (t : PTm k) (u : ZT k) :
    (u.subst (fun j => var j.succ)).subst (Syn.inst t) = u := by
  cases u with
  | mk p q =>
    simp only [ZT.subst, ZT.mk.injEq]
    constructor <;> (change Syn.subst (Syn.inst t) (Syn.shift _) = _; simp [Syn.subst_shift, Syn.inst])

-- ============================================================================
-- Definitions: `fitsTail` and mixed right-changed Gram checks
-- ============================================================================

def fitsTailRow (p A k l d t : PTm n) (u : ZT n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift l) ⟶ le (Syn.shift k) (var 0) ⟶
    fits (Syn.shift p) (cell (Syn.shift A) (Syn.shift t) (var 0)) (succ (Syn.shift d))
      (u.subst (fun j => var j.succ)))

def fitsTail (p A h k l d : PTm n) (u : ZT n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    fitsTailRow (Syn.shift p) (Syn.shift A) (Syn.shift k) (Syn.shift l) (Syn.shift d)
      (var 0) (u.subst (fun j => var j.succ)))

@[simp] theorem subst_fitsTailRow {m : ℕ} (σ : Fin n → PTm m)
    (p A k l d t : PTm n) (u : ZT n) :
    (fitsTailRow p A k l d t u).subst σ =
      fitsTailRow (Syn.subst σ p) (Syn.subst σ A) (Syn.subst σ k)
        (Syn.subst σ l) (Syn.subst σ d) (Syn.subst σ t) (u.subst σ) := by
  simp [fitsTailRow, subst_fits, subst_cell, Syn.subst_shift, Syn.shift_subst, shift_subst_zt]

@[simp] theorem subst_fitsTail {m : ℕ} (σ : Fin n → PTm m)
    (p A h k l d : PTm n) (u : ZT n) :
    (fitsTail p A h k l d u).subst σ =
      fitsTail (Syn.subst σ p) (Syn.subst σ A) (Syn.subst σ h)
        (Syn.subst σ k) (Syn.subst σ l) (Syn.subst σ d) (u.subst σ) := by
  simp [fitsTail, subst_fitsTailRow, Syn.subst_shift, Syn.shift_subst, shift_subst_zt]

def mixedFitsTest (p r F m P Q B_P B_Q X_P X_Q h k d S : PTm n)
    (u w_P w_Q e : ZT n) : Fm PTm n :=
  coefficients p F m ⋏
  fitsTail p P h zero r d u ⋏
  integralRect p B_P r r ⋏
  fitsTail p Q h zero r d u ⋏
  integralRect p B_Q r r ⋏
  fitsTail p P h r k d w_P ⋏
  fits p X_P (succ d) (-w_P) ⋏
  fitsTail p Q h r k d w_Q ⋏
  fits p X_Q (succ d) (-w_Q) ⋏
  zle (ZT.ofNat (S * (r + r)) * u) e

def mixedFitsProbe (p r F m P Q B_P B_Q X_P X_Q h k d S : PTm n)
    (u w_P w_Q e : ZT n) : Fm PTm n :=
  gramException p F m (mixed P B_P X_P h r k d) (mixed Q B_Q X_Q h r k d) h k (d + d) e ⟶
    mixedFitsTest p r F m P Q B_P B_Q X_P X_Q h k d S u w_P w_Q e

def mixedFitsNetRow (a E_I : ZB) (c : PTm 1)
    (p r F m P Q B_P B_Q X_P X_Q h k d S N x : PTm n) (u w_P w_Q : ZT n) : Fm PTm n :=
  (lt p N ⟶ mixedFitsProbe p r F m P Q B_P B_Q X_P X_Q h k d S u w_P w_Q
    (gramNetExponent a E_I c p x)) ⋏
  (le N p ⟶ mixedFitsProbe p r F m P Q B_P B_Q X_P X_Q h k d S u w_P w_Q
    (ZT.ofNat zero))

/-- Mixed right-changed and auxiliary-cleared Gram finite-place certificate. -/
def mixedFitsGramChecks (a E_I : ZB) (c : PTm 1) (u_D w_P w_Q : ZT 2)
    (r F m P Q B_P B_Q X_P X_Q h k d S N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (total (Syn.shift F) (Syn.shift m)
      (mixed (Syn.shift P) (Syn.shift B_P) (Syn.shift X_P) (Syn.shift h) (Syn.shift r) (Syn.shift k) (Syn.shift d))
      (mixed (Syn.shift Q) (Syn.shift B_Q) (Syn.shift X_Q) (Syn.shift h) (Syn.shift r) (Syn.shift k) (Syn.shift d))
      (Syn.shift h) (Syn.shift k) (Syn.shift d + Syn.shift d))) ⟶
    prime (var 0) ⟶
    mixedFitsNetRow a E_I c (var 0) (Syn.shift r) (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift B_P) (Syn.shift B_Q)
      (Syn.shift X_P) (Syn.shift X_Q) (Syn.shift h) (Syn.shift k) (Syn.shift d)
      (Syn.shift S) (Syn.shift N) (Syn.shift x)
      (u_D.subst ![var 0, Syn.shift x])
      (w_P.subst ![var 0, Syn.shift x])
      (w_Q.subst ![var 0, Syn.shift x]))

def mixedGraphTest (p r F m P Q _W_P _L_P _W_Q _L_Q X_P X_Q h k d S_sc : PTm n)
    (u w_P w_Q e : ZT n) : Fm PTm n :=
  coefficients p F m ⋏
  fitsTail p P h zero r d u ⋏
  fitsTail p Q h zero r d u ⋏
  fitsTail p P h r k d w_P ⋏
  fits p X_P (succ d) (-w_P) ⋏
  fitsTail p Q h r k d w_Q ⋏
  fits p X_Q (succ d) (-w_Q) ⋏
  zle (ZT.ofNat (S_sc * (r + r)) * u) e

def mixedGraphProbe (p r F m P Q W_P L_P W_Q L_Q X_P X_Q h k d S_sc : PTm n)
    (u w_P w_Q e : ZT n) : Fm PTm n :=
  gramException p F m
    (mixed P (S W_P L_P r) X_P h r k d)
    (mixed Q (S W_Q L_Q r) X_Q h r k d) h k (d + d) e ⟶
    mixedGraphTest p r F m P Q W_P L_P W_Q L_Q X_P X_Q h k d S_sc u w_P w_Q e

def mixedGraphNetRow (a E_I : ZB) (c : PTm 1)
    (p r F m P Q W_P L_P W_Q L_Q X_P X_Q h k d S_sc N x : PTm n) (u w_P w_Q : ZT n) : Fm PTm n :=
  (lt p N ⟶ mixedGraphProbe p r F m P Q W_P L_P W_Q L_Q X_P X_Q h k d S_sc u w_P w_Q
    (gramNetExponent a E_I c p x)) ⋏
  (le N p ⟶ mixedGraphProbe p r F m P Q W_P L_P W_Q L_Q X_P X_Q h k d S_sc u w_P w_Q
    (ZT.ofNat zero))

/-- Graph-basis specialization fixing `B_P = S W_P L_P r` and `B_Q = S W_Q L_Q r`
(no `integralRect` hypotheses needed). -/
def mixedGraphGramChecks (a E_I : ZB) (c : PTm 1) (u_D w_P w_Q : ZT 2)
    (r F m P Q W_P L_P W_Q L_Q X_P X_Q h k d S_sc N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (total (Syn.shift F) (Syn.shift m)
      (mixed (Syn.shift P) (S (Syn.shift W_P) (Syn.shift L_P) (Syn.shift r)) (Syn.shift X_P) (Syn.shift h) (Syn.shift r) (Syn.shift k) (Syn.shift d))
      (mixed (Syn.shift Q) (S (Syn.shift W_Q) (Syn.shift L_Q) (Syn.shift r)) (Syn.shift X_Q) (Syn.shift h) (Syn.shift r) (Syn.shift k) (Syn.shift d))
      (Syn.shift h) (Syn.shift k) (Syn.shift d + Syn.shift d))) ⟶
    prime (var 0) ⟶
    mixedGraphNetRow a E_I c (var 0) (Syn.shift r) (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift W_P) (Syn.shift L_P) (Syn.shift W_Q) (Syn.shift L_Q)
      (Syn.shift X_P) (Syn.shift X_Q) (Syn.shift h) (Syn.shift k) (Syn.shift d)
      (Syn.shift S_sc) (Syn.shift N) (Syn.shift x)
      (u_D.subst ![var 0, Syn.shift x])
      (w_P.subst ![var 0, Syn.shift x])
      (w_Q.subst ![var 0, Syn.shift x]))

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Convert `fits p C H u` into weighted integrality against `ratio p u.pos u.neg`. -/
theorem fits_to_weighted_ratio (p C H : PTm n) (u : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] fits p C H u) :
    Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.coefficients
      p (ratio p u.pos u.neg) C H :=
  (coefficients_iff_exponent C H hp (value_ratio p u.pos u.neg hp)).iffMpr h

/-- 2. Convert `fits p C H (-w)` into weighted integrality against `reciprocal (ratio p w.pos w.neg)`. -/
theorem fits_neg_to_weighted_reciprocal (p C H : PTm n) (w : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] fits p C H (-w)) :
    Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.coefficients
      p (reciprocal (ratio p w.pos w.neg)) C H :=
  (coefficients_iff_exponent C H hp
    (reciprocal_value hp (value_ratio p w.pos w.neg hp))).iffMpr h

/-- 3. Convert `fitsTail` into `RationalIntegralColumns.weightedTail` at `ratio p u.pos u.neg`. -/
theorem fitsTail_to_weightedTail (p A h k l d : PTm n) (u : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (src : Γ ⊢[PRAAx] fitsTail p A h k l d u) :
    Γ ⊢[PRAAx] weightedTail p (ratio p u.pos u.neg) A h k l d := by
  unfold weightedTail _root_.LeanProofs.IPRA.Analysis.RationalIntegralColumns.weightedRow
  ipra_enter [ht, hi, hj] with [hp, src]
    using [_root_.LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime,
      subst_fitsTail, _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.subst_coefficients,
      subst_cell, _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.subst_ratio]
  ipra_scope [t, i] sh Δ
  ipra_specialize src at t as row with [ht] using [fitsTail, subst_fitsTailRow, inst_shift_zt]
  ipra_specialize row at i as cel with [hi, hj] using [fitsTailRow, subst_fits, subst_cell, inst_shift_zt]
  exact fits_to_weighted_ratio _ _ _ _ hp cel

/-- 4. Monotonicity of `fitsTail` in the valuation floor `u`. -/
theorem fitsTail_mono (p A h k l d : PTm n) (u u' : ZT n)
    (hu : Γ ⊢[PRAAx] zle u u') (src : Γ ⊢[PRAAx] fitsTail p A h k l d u) :
    Γ ⊢[PRAAx] fitsTail p A h k l d u' := by
  unfold fitsTail fitsTailRow
  ipra_enter [ht, hi, hj] with [hu, src]
    using [subst_fitsTail, subst_fitsTailRow, subst_fits, subst_cell]
  ipra_scope [t, i] sh Δ
  ipra_specialize src at t as row with [ht] using [fitsTail, subst_fitsTailRow, inst_shift_zt]
  ipra_specialize row at i as cel with [hi, hj] using [fitsTailRow, subst_fits, subst_cell, inst_shift_zt]
  exact fits_mono hu cel

/-- 5. Build `RationalIntegralColumns.auxiliary` from `fitsTail` and `fits` on `X` at `-w`. -/
theorem auxiliary_of_fitsTail (p A X h r k d : PTm n) (w : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] fitsTail p A h r k d w)
    (hX : Γ ⊢[PRAAx] fits p X (succ d) (-w)) :
    Γ ⊢[PRAAx] auxiliary p A X h r k d :=
  auxiliary_of_weights hp
    (multiply_reciprocal_right (ratio p w.pos w.neg) (value_ratio p w.pos w.neg hp).andE₁)
    (fitsTail_to_weightedTail p A h r k d w hp hA)
    (fits_neg_to_weighted_reciprocal p X (succ d) w hp hX)

/-- 6. Mixed-column weighted Gram condition from an integral right change `B`. -/
theorem mixed_columns_of_integral_change (p A B X h r k d : PTm n) (u w : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hrk : Γ ⊢[PRAAx] le r k)
    (hshort : Γ ⊢[PRAAx] fitsTail p A h zero r d u)
    (hB : Γ ⊢[PRAAx] integralRect p B r r)
    (htail : Γ ⊢[PRAAx] fitsTail p A h r k d w)
    (hX : Γ ⊢[PRAAx] fits p X (succ d) (-w)) :
    Γ ⊢[PRAAx] columns p (ratio p u.pos u.neg) r (mixed A B X h r k d) h k (d + d) :=
  mixed_columns hp hrk
    (weighted_change_right hp (fitsTail_to_weightedTail p A h zero r d u hp hshort) hB)
    (auxiliary_of_fitsTail p A X h r k d w hp htail hX)

/-- 7. Mixed-column weighted Gram condition for the graph basis `S W L r` (no `integralRect`). -/
theorem mixed_columns_of_graph_change (p A W L X h r k d : PTm n) (u w : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hrk : Γ ⊢[PRAAx] le r k)
    (hshort : Γ ⊢[PRAAx] fitsTail p A h zero r d u)
    (htail : Γ ⊢[PRAAx] fitsTail p A h r k d w)
    (hX : Γ ⊢[PRAAx] fits p X (succ d) (-w)) :
    Γ ⊢[PRAAx] columns p (ratio p u.pos u.neg) r (mixed A (S W L r) X h r k d) h k (d + d) :=
  mixed_columns hp hrk
    (weighted_graph W L hp (fitsTail_to_weightedTail p A h zero r d u hp hshort))
    (auxiliary_of_fitsTail p A X h r k d w hp htail hX)

/-- 8. Convert `mixedFitsTest` into `RationalWeightedGramPrice.test` on the mixed tables. -/
theorem mixedFitsTest_to_weightedGramPrice
    (p r F m P Q B_P B_Q X_P X_Q h k d S_sc : PTm n) (u w_P w_Q e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hrk : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] mixedFitsTest p r F m P Q B_P B_Q X_P X_Q h k d S_sc u w_P w_Q e) :
    Γ ⊢[PRAAx] test p r F m (mixed P B_P X_P h r k d) (mixed Q B_Q X_Q h r k d)
      h k (d + d) S_sc u e := by
  have hF := src.andE₁
  have r1 := src.andE₂
  have hPs := r1.andE₁
  have r2 := r1.andE₂
  have hBP := r2.andE₁
  have r3 := r2.andE₂
  have hQs := r3.andE₁
  have r4 := r3.andE₂
  have hBQ := r4.andE₁
  have r5 := r4.andE₂
  have hPt := r5.andE₁
  have r6 := r5.andE₂
  have hXP := r6.andE₁
  have r7 := r6.andE₂
  have hQt := r7.andE₁
  have r8 := r7.andE₂
  have hXQ := r8.andE₁
  have hsh := r8.andE₂
  exact .andI (.andI hF (.andI
    (mixed_columns_of_integral_change p P B_P X_P h r k d u w_P hp hrk hPs hBP hPt hXP)
    (mixed_columns_of_integral_change p Q B_Q X_Q h r k d u w_Q hp hrk hQs hBQ hQt hXQ))) hsh

/-- 9. Convert `mixedFitsProbe` into `columnShiftProbe` on the mixed tables. -/
theorem mixedFitsProbe_to_columnShift
    (p r F m P Q B_P B_Q X_P X_Q h k d S_sc : PTm n) (u w_P w_Q e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hrk : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] mixedFitsProbe p r F m P Q B_P B_Q X_P X_Q h k d S_sc u w_P w_Q e) :
    Γ ⊢[PRAAx] columnShiftProbe p r F m
      (mixed P B_P X_P h r k d) (mixed Q B_Q X_Q h r k d) h k (d + d) S_sc u e :=
  .impI (mixedFitsTest_to_weightedGramPrice p r F m P Q B_P B_Q X_P X_Q h k d S_sc u w_P w_Q e
    hp.wk hrk.wk (src.wk.impE Prf.hyp0))

/-- 10. Convert `mixedFitsGramChecks` into `columnShiftGramChecks` on the mixed tables. -/
theorem mixedFitsGramChecks_to_columnShift (a E_I : ZB) (c : PTm 1) (u_D w_P w_Q : ZT 2)
    (r F m P Q B_P B_Q X_P X_Q h k d S_sc N x : PTm n)
    (hrk : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] mixedFitsGramChecks a E_I c u_D w_P w_Q r F m P Q B_P B_Q X_P X_Q h k d S_sc N x) :
    Γ ⊢[PRAAx] columnShiftGramChecks a E_I c u_D r F m
      (mixed P B_P X_P h r k d) (mixed Q B_Q X_Q h r k d) h k (d + d) S_sc N x := by
  unfold columnShiftGramChecks columnShiftRow
  have eP : Syn.shift (mixed P B_P X_P h r k d) =
      mixed (Syn.shift P) (Syn.shift B_P) (Syn.shift X_P) (Syn.shift h) (Syn.shift r) (Syn.shift k) (Syn.shift d) :=
    subst_mixed (fun i => var i.succ) P B_P X_P h r k d
  have eQ : Syn.shift (mixed Q B_Q X_Q h r k d) =
      mixed (Syn.shift Q) (Syn.shift B_Q) (Syn.shift X_Q) (Syn.shift h) (Syn.shift r) (Syn.shift k) (Syn.shift d) :=
    subst_mixed (fun i => var i.succ) Q B_Q X_Q h r k d
  have ed : Syn.shift (d + d) = Syn.shift d + Syn.shift d :=
    PTm.subst_add (fun i => var i.succ) d d
  rw [eP, eQ, ed]
  ipra_enter [hlt, hp] with [hrk]
  have row := (src.allOpen.wk.wk.impE hlt).impE hp
  exact .andI
    (.impI (mixedFitsProbe_to_columnShift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hp.wk hrk.wk (row.andE₁.wk.impE Prf.hyp0)))
    (.impI (mixedFitsProbe_to_columnShift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hp.wk hrk.wk (row.andE₂.wk.impE Prf.hyp0)))

/-- 11. Convert `mixedGraphGramChecks` into `mixedFitsGramChecks`, discharging `integralRect`
automatically via `RationalGraphColumns.spec`. -/
theorem mixedGraphGramChecks_to_mixedFits (a E_I : ZB) (c : PTm 1) (u_D w_P w_Q : ZT 2)
    (r F m P Q W_P L_P W_Q L_Q X_P X_Q h k d S_sc N x : PTm n)
    (src : Γ ⊢[PRAAx] mixedGraphGramChecks a E_I c u_D w_P w_Q r F m P Q W_P L_P W_Q L_Q X_P X_Q h k d S_sc N x) :
    Γ ⊢[PRAAx] mixedFitsGramChecks a E_I c u_D w_P w_Q r F m P Q
      (S W_P L_P r) (S W_Q L_Q r) X_P X_Q h k d S_sc N x := by
  unfold mixedFitsGramChecks mixedFitsNetRow
  have eP : Syn.shift (S W_P L_P r) = S (Syn.shift W_P) (Syn.shift L_P) (Syn.shift r) :=
    subst_S (fun i => var i.succ) W_P L_P r
  have eQ : Syn.shift (S W_Q L_Q r) = S (Syn.shift W_Q) (Syn.shift L_Q) (Syn.shift r) :=
    subst_S (fun i => var i.succ) W_Q L_Q r
  rw [eP, eQ]
  ipra_enter [hlt, hp]
  have hrow := (src.allOpen.wk.wk.impE hlt).impE hp
  have hBP := integral_of_integer hp (spec (Syn.shift W_P) (Syn.shift L_P) (Syn.shift r)).andE₁
  have hBQ := integral_of_integer hp (spec (Syn.shift W_Q) (Syn.shift L_Q) (Syn.shift r)).andE₁
  refine .andI (.impI (.impI ?_)) (.impI (.impI ?_))
  · have t := (hrow.andE₁.wk.impE Prf.hyp0).wk.impE Prf.hyp0
    exact .andI t.andE₁ (.andI t.andE₂.andE₁ (.andI hBP.wk.wk
      (.andI t.andE₂.andE₂.andE₁ (.andI hBQ.wk.wk t.andE₂.andE₂.andE₂))))
  · have t := (hrow.andE₂.wk.impE Prf.hyp0).wk.impE Prf.hyp0
    exact .andI t.andE₁ (.andI t.andE₂.andE₁ (.andI hBP.wk.wk
      (.andI t.andE₂.andE₂.andE₁ (.andI hBQ.wk.wk t.andE₂.andE₂.andE₂))))

#print axioms fits_to_weighted_ratio
#print axioms fits_neg_to_weighted_reciprocal
#print axioms fitsTail_to_weightedTail
#print axioms fitsTail_mono
#print axioms auxiliary_of_fitsTail
#print axioms mixed_columns_of_integral_change
#print axioms mixed_columns_of_graph_change
#print axioms mixedFitsTest_to_weightedGramPrice
#print axioms mixedFitsProbe_to_columnShift
#print axioms mixedFitsGramChecks_to_columnShift
#print axioms mixedGraphGramChecks_to_mixedFits

end LeanProofs.IPRA.Analysis.MixedTableColumnCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` bridges (5 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (embeddingBlend embeddingLift)
open _root_.LeanProofs.IPRA.Analysis.MixedTableColumnCertificates
  (mixedFitsGramChecks_to_columnShift mixedGraphGramChecks_to_mixedFits)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets (toGramRates)
open _root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates
  (negFeeProfile prescribedBelowChecks prescribedRatioCap prescribed_exact_below)
open _root_.LeanProofs.IPRA.Analysis.RationalGraphColumns (S)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMixedColumns (mixed)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Replace `(left, right, entryDegree)` with the mixed right-changed tables at degree `d + d`. -/
def withMixedTables (a : CorrectedGramData n) (B_P B_Q X_P X_Q r : PTm n) :
    CorrectedGramData n :=
  { a with
    left := mixed a.left B_P X_P a.rowCount r a.columnCount a.entryDegree
    right := mixed a.right B_Q X_Q a.rowCount r a.columnCount a.entryDegree
    entryDegree := a.entryDegree + a.entryDegree }

/-- Graph-basis specialization fixing `B_P = S W_P L_P r` and `B_Q = S W_Q L_Q r`. -/
def withGraphMixedTables (a : CorrectedGramData n) (W_P L_P W_Q L_Q X_P X_Q r : PTm n) :
    CorrectedGramData n :=
  a.withMixedTables (S W_P L_P r) (S W_Q L_Q r) X_P X_Q r

/-- Mixed right-changed and auxiliary-cleared Gram certificate on `a`. -/
def mixedFitsGramChecks (a : CorrectedGramData n) (a_zb E_I : ZB) (c : PTm 1)
    (B_P B_Q X_P X_Q : PTm n) (u_D w_P w_Q : ZT 2) (r S_sc N x : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.MixedTableColumnCertificates.mixedFitsGramChecks
    a_zb E_I c u_D w_P w_Q r a.modulus a.degree a.left a.right B_P B_Q X_P X_Q
    a.rowCount a.columnCount a.entryDegree S_sc N x

/-- Graph-basis mixed Gram certificate on `a` (no `integralRect` hypotheses). -/
def mixedGraphGramChecks (a : CorrectedGramData n) (a_zb E_I : ZB) (c : PTm 1)
    (W_P L_P W_Q L_Q X_P X_Q : PTm n) (u_D w_P w_Q : ZT 2) (r S_sc N x : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.MixedTableColumnCertificates.mixedGraphGramChecks
    a_zb E_I c u_D w_P w_Q r a.modulus a.degree a.left a.right W_P L_P W_Q L_Q X_P X_Q
    a.rowCount a.columnCount a.entryDegree S_sc N x

/-- 1. Joint `nonzero` and `signedBounds` for mixed tables with prescribed scalars. -/
theorem mixedFits_and_prescribedScalars_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (f_G f_Z : ZT 2)
    (B_P B_Q X_P X_Q r S_sc N C : PTm 1) (u_D w_P w_Q : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withMixedTables B_P B_Q X_P X_Q r).fullRankOf
      (a.withMixedTables B_P B_Q X_P X_Q r).D)
    (hD_chk : Δ ⊢[PRAAx] a.mixedFitsGramChecks a_zb (fees I_zb one a.degree) S_sc
      B_P B_Q X_P X_Q u_D w_P w_Q r S_sc N (var 0))
    (hG_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees G_zb one a.degree) f_G S_sc N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees Z_zb one a.degree) f_Z S_sc N (var 0)) :
    let fm := a.withMixedTables B_P B_Q X_P X_Q r
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars f_G f_Z (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree := by
  let fm := a.withMixedTables B_P B_Q X_P X_Q r
  exact fm.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed f_G (var 0) N)
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed f_Z (var 0) N)
    r S_sc N C u_D hN hm hr hD_rk
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed_nonzero f_G (var 0) N)
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed_nonzero f_Z (var 0) N)
    (mixedFitsGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S_sc u_D w_P w_Q
      r a.modulus a.degree a.left a.right B_P B_Q X_P X_Q a.rowCount a.columnCount
      a.entryDegree S_sc N (var 0) hr hD_chk)
    (_root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates.prescribed_scalarValChecks
      (fees G_zb one a.degree) f_G S_sc N (var 0) hG_chk)
    (_root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates.prescribed_scalarValChecks
      (fees Z_zb one a.degree) f_Z S_sc N (var 0) hZ_chk)

/-- 2. Graph-basis specialization discharging `integralRect` automatically. -/
theorem mixedGraph_and_prescribedScalars_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (f_G f_Z : ZT 2)
    (W_P L_P W_Q L_Q X_P X_Q r S_sc N C : PTm 1) (u_D w_P w_Q : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withGraphMixedTables W_P L_P W_Q L_Q X_P X_Q r).fullRankOf
      (a.withGraphMixedTables W_P L_P W_Q L_Q X_P X_Q r).D)
    (hD_chk : Δ ⊢[PRAAx] a.mixedGraphGramChecks a_zb (fees I_zb one a.degree) S_sc
      W_P L_P W_Q L_Q X_P X_Q u_D w_P w_Q r S_sc N (var 0))
    (hG_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees G_zb one a.degree) f_G S_sc N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees Z_zb one a.degree) f_Z S_sc N (var 0)) :
    let fm := a.withGraphMixedTables W_P L_P W_Q L_Q X_P X_Q r
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars f_G f_Z (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree :=
  a.mixedFits_and_prescribedScalars_settled_at a_zb I_zb G_zb Z_zb f_G f_Z
    (S W_P L_P r) (S W_Q L_Q r) X_P X_Q r S_sc N C u_D w_P w_Q
    hN hm hr hD_rk
    (mixedGraphGramChecks_to_mixedFits a_zb (fees I_zb one a.degree) S_sc u_D w_P w_Q
      r a.modulus a.degree a.left a.right W_P L_P W_Q L_Q X_P X_Q a.rowCount a.columnCount
      a.entryDegree S_sc N (var 0) hD_chk)
    hG_chk hZ_chk

/-- 3. Exact-fee `S = one` graph-basis specialization (no `integralRect` or scalar checks). -/
theorem mixedGraph_and_exactPrescribed_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB)
    (W_P L_P W_Q L_Q X_P X_Q r N C : PTm 1) (u_D w_P w_Q : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withGraphMixedTables W_P L_P W_Q L_Q X_P X_Q r).fullRankOf
      (a.withGraphMixedTables W_P L_P W_Q L_Q X_P X_Q r).D)
    (hD_chk : Δ ⊢[PRAAx] a.mixedGraphGramChecks a_zb (fees I_zb one a.degree) one
      W_P L_P W_Q L_Q X_P X_Q u_D w_P w_Q r one N (var 0)) :
    let fm := a.withGraphMixedTables W_P L_P W_Q L_Q X_P X_Q r
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars (negFeeProfile (fees G_zb one a.degree))
      (negFeeProfile (fees Z_zb one a.degree)) (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend one) N C (var 0)) C (fc.q r) one fm.degree :=
  a.mixedGraph_and_prescribedScalars_settled_at a_zb I_zb G_zb Z_zb
    (negFeeProfile (fees G_zb one a.degree)) (negFeeProfile (fees Z_zb one a.degree))
    W_P L_P W_Q L_Q X_P X_Q r one N C u_D w_P w_Q
    hN hm hr hD_rk hD_chk
    (prescribed_exact_below (fees G_zb one a.degree) N (var 0))
    (prescribed_exact_below (fees Z_zb one a.degree) N (var 0))

/-- 4. All three factor `norms` for mixed tables with prescribed scalars. -/
theorem mixedPrescribed_norms_of_strict (a : CorrectedGramData n)
    (B_P B_Q X_P X_Q : PTm n) (f_G f_Z : ZT 2)
    (x N r D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withMixedTables B_P B_Q X_P X_Q r).separable W)
    (tests : Γ ⊢[PRAAx] (a.withMixedTables B_P B_Q X_P X_Q r).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withMixedTables B_P B_Q X_P X_Q r).auxiliary r)))
    (hG_cap : Γ ⊢[PRAAx] prescribedRatioCap f_G
      (toGramRates b D ((a.withMixedTables B_P B_Q X_P X_Q r).auxiliary r)).gammaNum
      (toGramRates b D ((a.withMixedTables B_P B_Q X_P X_Q r).auxiliary r)).gammaDen N x)
    (hZ_cap : Γ ⊢[PRAAx] prescribedRatioCap f_Z
      (toGramRates b D ((a.withMixedTables B_P B_Q X_P X_Q r).auxiliary r)).volumeNum
      (toGramRates b D ((a.withMixedTables B_P B_Q X_P X_Q r).auxiliary r)).volumeDen N x) :
    let fm := a.withMixedTables B_P B_Q X_P X_Q r
    Γ ⊢[PRAAx] (fm.withPrescribedScalars f_G f_Z x N).norms r
      (toGramRates b D (fm.auxiliary r)) :=
  (a.withMixedTables B_P B_Q X_P X_Q r).prescribedScalars_norms_of_strict f_G f_Z x N r D b
    W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hG_cap hZ_cap

/-- 5. Logarithmic bound for mixed tables with prescribed scalars. -/
theorem mixedPrescribed_log_of_strict (a : CorrectedGramData n)
    (B_P B_Q X_P X_Q : PTm n) (f_G f_Z : ZT 2)
    (x N r P D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withMixedTables B_P B_Q X_P X_Q r).separable W)
    (tests : Γ ⊢[PRAAx] (a.withMixedTables B_P B_Q X_P X_Q r).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withMixedTables B_P B_Q X_P X_Q r).auxiliary r)))
    (hD_rk : Γ ⊢[PRAAx] (a.withMixedTables B_P B_Q X_P X_Q r).fullRankOf
      (a.withMixedTables B_P B_Q X_P X_Q r).D)
    (hG_cap : Γ ⊢[PRAAx] prescribedRatioCap f_G
      (toGramRates b D ((a.withMixedTables B_P B_Q X_P X_Q r).auxiliary r)).gammaNum
      (toGramRates b D ((a.withMixedTables B_P B_Q X_P X_Q r).auxiliary r)).gammaDen N x)
    (hZ_cap : Γ ⊢[PRAAx] prescribedRatioCap f_Z
      (toGramRates b D ((a.withMixedTables B_P B_Q X_P X_Q r).auxiliary r)).volumeNum
      (toGramRates b D ((a.withMixedTables B_P B_Q X_P X_Q r).auxiliary r)).volumeDen N x) :
    let fm := a.withMixedTables B_P B_Q X_P X_Q r
    Γ ⊢[PRAAx] logBound ((fm.withPrescribedScalars f_G f_Z x N).q r) P D
      (ZT.ofNat (fm.degree * P) * b.padded.arch (fm.auxiliary r)) :=
  (a.withMixedTables B_P B_Q X_P X_Q r).prescribedScalars_log_of_strict f_G f_Z x N r P D b
    W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hD_rk hG_cap hZ_cap

#print axioms mixedFits_and_prescribedScalars_settled_at
#print axioms mixedGraph_and_prescribedScalars_settled_at
#print axioms mixedGraph_and_exactPrescribed_settled_at
#print axioms mixedPrescribed_norms_of_strict
#print axioms mixedPrescribed_log_of_strict

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
