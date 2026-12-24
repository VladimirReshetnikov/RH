import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.EulerDomination
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.UniformConstantGeomShellBounds

/-! # Unconditional full-prime Euler domination bounds on `natEulerTable`

Bridges `EulerDomination.euler_domination`, `PowerCleared` (`A`, `Dn`, `ProdP`,
`DenE`, `pBt`, `dBt`), and `Harmonic.dyadic` directly to `WeightedSelection` on
`natEulerTable` via the canonical prime selector

```
natPrimeSelector := monus one (isP (succ (succ (var 0))))
```

which selects slot `i` iff `succ (succ i)` is prime. This establishes
**unconditionally in iPRA**:

1. The exact cross-product identity
   `weight natEulerTable natPrimeSelector N z · Dn (2 + N) = denominator natEulerTable N z · A (2 + N)`.
2. The dyadic Euler-product lower bound
   `(2 + t) · DenE (2^t) ≤ 2 · ProdP (2^t)` and its `natEulerTable` corollaries
   `E · d^m ≤ 2^m · w^m` whenever `2^E ≤ 2 + N`, `E ≥ 2`, `m ≥ 1`.
3. Specializations of `UniformConstantGeomShellBounds` to `H := natPrimeSelector`
   and `A₁ := pw two m`, completely eliminating `low_H`, `hA₁`, and `h_prime`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation mem_neg_iff)
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerCleared
  (A Dn ProdP DenE pBt dBt A_succ Dn_succ pBt_zero pBt_one dBt_zero dBt_one)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerDomination (two_add euler_domination Dn_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (dyadic pw2_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (dvd_fact fact_pos)
open LeanProofs.IPRA.Analysis.Products (fact)
open ReciprocalWindow
  (remaining product_layers projectedProduct primeOnlyProfile
   weightedPrimeBase weighted_prime_product_layers allowance weightedProductBound)
open WeightedSelection (base denominator weight selected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem isP_zero_np : Γ ⊢[PRAAx] isP (zero : PTm n) ≐ zero :=
  mul_eq_zero_of_left ((Common.congrSg (zero_monus _)).eqTrans Algebra.CubeRootTwo.sg_zero)

private theorem isP_one_np : Γ ⊢[PRAAx] isP (one : PTm n) ≐ zero :=
  mul_eq_zero_of_left ((Common.congrSg (Order.succ_le_succ (monus_zero _))).eqTrans
    Algebra.CubeRootTwo.sg_zero)

private theorem A_two_eq_one : Γ ⊢[PRAAx] A (two : PTm n) ≐ one :=
  (A_succ one).eqTrans
    ((congrMul
      ((A_succ zero).eqTrans
        ((congrMul (prod_zero _ zero) (pBt_zero isP_zero_np)).eqTrans (one_mul one)))
      (pBt_zero isP_one_np)).eqTrans (one_mul one))

private theorem Dn_two_eq_one : Γ ⊢[PRAAx] Dn (two : PTm n) ≐ one :=
  (Dn_succ one).eqTrans
    ((congrMul
      ((Dn_succ zero).eqTrans
        ((congrMul (prod_zero _ zero) (dBt_zero isP_zero_np)).eqTrans (one_mul one)))
      (dBt_zero isP_one_np)).eqTrans (one_mul one))

private theorem base_natEuler_eq (i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (WeightedSelection.base natEulerTable) i z ≐ succ i := by
  simp only [WeightedSelection.base, natEulerTable, inst2, PTm.subst_succ,
    Syn.subst_var, Matrix.cons_val_zero]
  exact .eqRefl _

private theorem one_le_two_np : Γ ⊢[PRAAx] le one two := le_succ_self one

-- ============================================================================
-- Section 1: Canonical prime selector and exact `PowerCleared` cross-identity
-- ============================================================================

/-- Canonical selector on `natEulerTable` selecting slot `i` iff `i + 2` is prime. -/
def natPrimeSelector : PTm 2 :=
  monus one (isP (succ (succ (var 0))))

/-- Evaluation lemma for `natPrimeSelector`. -/
theorem natPrimeSelector_at (i z : PTm n) :
    Γ ⊢[PRAAx] inst2 natPrimeSelector i z ≐ monus one (isP (succ (succ i))) := by
  unfold natPrimeSelector inst2
  rw [PTm.subst_monus, subst_isP]
  simp only [PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero,
    ConciseIPRA.PTm.subst_zero]
  exact .eqRefl _

/-- `natPrimeSelector` selects slot `i` iff `succ (succ i)` is prime. -/
theorem selected_natPrimeSelector_iff {D : PRAModel} {x : D.V} (i z : PTm 1) :
    selected D x natPrimeSelector i z ↔ (isP (succ (succ i)) ≐ one) ∈ theory D x := by
  unfold selected
  constructor
  · intro hsel
    rcases GeneratedModels.mem_or_iff.mp (of_derivation (M := D) (x := x) .nil
        (isP_01 (succ (succ i)))) with h0 | h1
    · exfalso
      have hbad : Fm.bot ∈ theory D x := by
        ipra_derive [hsel, h0]
        have heq1 : _ ⊢[PRAAx] inst2 natPrimeSelector i z ≐ one :=
          (natPrimeSelector_at i z).eqTrans
            ((congrMonus (.eqRefl one) h0).eqTrans (monus_zero one))
        exact succ_ne_zero (heq1.eqSymm.eqTrans hsel)
      exact hbad
    · exact h1
  · intro hp
    ipra_derive [hp]
    exact (natPrimeSelector_at i z).eqTrans
      ((congrMonus (.eqRefl one) hp).eqTrans (Order.succ_le_succ (monus_zero zero)))

/-- Single-slot cross-product identity relating `natPrimeSelector` to `PowerCleared.{pBt,dBt}`. -/
theorem natPrime_factor_mul_dBt (i z : PTm n) :
    Γ ⊢[PRAAx]
      inst2 (WeightedSelection.factor natEulerTable natPrimeSelector) i z *
        dBt (succ (succ i)) ≐
      inst2 (WeightedSelection.base natEulerTable) i z * pBt (succ (succ i)) := by
  have hfac : Γ ⊢[PRAAx]
      inst2 (WeightedSelection.factor natEulerTable natPrimeSelector) i z ≐
      succ i + eqb (inst2 natPrimeSelector i z) zero := by
    simp only [WeightedSelection.factor, WeightedSelection.base, natEulerTable, inst2,
      PTm.subst_add, PTm.subst_succ, subst_eqb, ConciseIPRA.PTm.subst_zero,
      Syn.subst_var, Matrix.cons_val_zero]
    exact .eqRefl _
  refine .orE (isP_01 (succ (succ i))) ?_ ?_
  · have h0 : ((isP (succ (succ i)) ≐ zero) :: Γ) ⊢[PRAAx] isP (succ (succ i)) ≐ zero := Prf.hyp0
    have hsel_one : ((isP (succ (succ i)) ≐ zero) :: Γ) ⊢[PRAAx]
        inst2 natPrimeSelector i z ≐ one :=
      (natPrimeSelector_at i z).eqTrans
        ((congrMonus (.eqRefl one) h0).eqTrans (monus_zero one))
    have hne : ((isP (succ (succ i)) ≐ zero) :: Γ) ⊢[PRAAx]
        neg (inst2 natPrimeSelector i z ≐ zero) :=
      .impI (succ_ne_zero (hsel_one.wk.eqSymm.eqTrans Prf.hyp0))
    have hL : ((isP (succ (succ i)) ≐ zero) :: Γ) ⊢[PRAAx]
        inst2 (WeightedSelection.factor natEulerTable natPrimeSelector) i z *
          dBt (succ (succ i)) ≐ succ i :=
      (congrMul
        (hfac.wk.eqTrans ((congrAdd (.eqRefl (succ i)) (eqb_of_ne hne)).eqTrans (add_zero _)))
        (dBt_zero h0)).eqTrans (Common.mul_one_right (succ i))
    have hR : ((isP (succ (succ i)) ≐ zero) :: Γ) ⊢[PRAAx]
        inst2 (WeightedSelection.base natEulerTable) i z * pBt (succ (succ i)) ≐ succ i :=
      (congrMul (base_natEuler_eq i z) (pBt_zero h0)).eqTrans (Common.mul_one_right (succ i))
    exact hL.eqTrans hR.eqSymm
  · have h1 : ((isP (succ (succ i)) ≐ one) :: Γ) ⊢[PRAAx] isP (succ (succ i)) ≐ one := Prf.hyp0
    have hsel_zero : ((isP (succ (succ i)) ≐ one) :: Γ) ⊢[PRAAx]
        inst2 natPrimeSelector i z ≐ zero :=
      (natPrimeSelector_at i z).eqTrans
        ((congrMonus (.eqRefl one) h1).eqTrans (Order.succ_le_succ (monus_zero zero)))
    have hL : ((isP (succ (succ i)) ≐ one) :: Γ) ⊢[PRAAx]
        inst2 (WeightedSelection.factor natEulerTable natPrimeSelector) i z *
          dBt (succ (succ i)) ≐ succ (succ i) * succ i :=
      congrMul
        (hfac.wk.eqTrans ((congrAdd (.eqRefl (succ i)) (eqb_of_eq hsel_zero)).eqTrans
          (succ_eq_add_one (succ i)).eqSymm))
        ((dBt_one h1).eqTrans (pred_succ (succ i)))
    have hR : ((isP (succ (succ i)) ≐ one) :: Γ) ⊢[PRAAx]
        inst2 (WeightedSelection.base natEulerTable) i z * pBt (succ (succ i)) ≐
        succ i * succ (succ i) :=
      congrMul (base_natEuler_eq i z) (pBt_one h1)
    exact hL.eqTrans ((mul_comm (succ (succ i)) (succ i)).eqTrans hR.eqSymm)

/-- Exact cross-product identity relating `natPrimeSelector`'s Euler product on
`[0, N)` to `PowerCleared.A (2 + N) / Dn (2 + N)`. -/
theorem natPrime_weight_mul_Dn_eq (N z : PTm n) :
    Γ ⊢[PRAAx]
      ap2 (prodF (WeightedSelection.factor natEulerTable natPrimeSelector)) N z *
        Dn (two + N) ≐
      ap2 (prodF (WeightedSelection.base natEulerTable)) N z * A (two + N) := by
  ipra_induct N using [subst_ap2, PTm.subst_add, PTm.subst_mul, PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, two]
  · exact (congrMul (prod_zero _ z)
      ((congrAp2 (prodF PowerCleared.dB) (add_zero two) (.eqRefl zero)).eqTrans Dn_two_eq_one)).eqTrans
      ((one_mul one).eqTrans
        ((congrMul (prod_zero _ z)
          ((congrAp2 (prodF PowerCleared.pB) (add_zero two) (.eqRefl zero)).eqTrans A_two_eq_one)).eqTrans
          (one_mul one)).eqSymm)
  · ipra_step [ih] using [subst_ap2, PTm.subst_add, PTm.subst_mul, PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero, two]
    ipra_scope k _ Δ shifting [z]
    have h2s : Δ ⊢[PRAAx] two + succ k ≐ succ (two + k) := add_succ two k
    have h2ss : Δ ⊢[PRAAx] two + k ≐ succ (succ k) := two_add k
    have hstep := natPrime_factor_mul_dBt (Γ := Δ) k z'
    have hDn : Δ ⊢[PRAAx] Dn (two + succ k) ≐ Dn (two + k) * dBt (succ (succ k)) :=
      (congrAp2 (prodF PowerCleared.dB) h2s (.eqRefl zero)).eqTrans
        ((Dn_succ (two + k)).eqTrans (congrMul (.eqRefl _) (by
          exact congrAdd (congrMul (Mobius.congrIsP h2ss) (congrPred h2ss))
            (congrMonus (.eqRefl one) (Mobius.congrIsP h2ss)))))
    have hA : Δ ⊢[PRAAx] A (two + succ k) ≐ A (two + k) * pBt (succ (succ k)) :=
      (congrAp2 (prodF PowerCleared.pB) h2s (.eqRefl zero)).eqTrans
        ((A_succ (two + k)).eqTrans (congrMul (.eqRefl _) (by
          exact congrAdd (congrMul (Mobius.congrIsP h2ss) h2ss)
            (congrMonus (.eqRefl one) (Mobius.congrIsP h2ss)))))
    have hL : Δ ⊢[PRAAx]
        ap2 (prodF (WeightedSelection.factor natEulerTable natPrimeSelector)) (succ k) z' *
          Dn (two + succ k) ≐
        (ap2 (prodF (WeightedSelection.factor natEulerTable natPrimeSelector)) k z' * Dn (two + k)) *
          (inst2 (WeightedSelection.factor natEulerTable natPrimeSelector) k z' *
            dBt (succ (succ k))) :=
      (congrMul (prod_succ' _ k z') hDn).eqTrans (by ipra_ring)
    have hR : Δ ⊢[PRAAx]
        (ap2 (prodF (WeightedSelection.base natEulerTable)) k z' * A (two + k)) *
          (inst2 (WeightedSelection.base natEulerTable) k z' * pBt (succ (succ k))) ≐
        ap2 (prodF (WeightedSelection.base natEulerTable)) (succ k) z' * A (two + succ k) :=
      (by ipra_ring : Δ ⊢[PRAAx]
          (ap2 (prodF (WeightedSelection.base natEulerTable)) k z' * A (two + k)) *
            (inst2 (WeightedSelection.base natEulerTable) k z' * pBt (succ (succ k))) ≐
          (ap2 (prodF (WeightedSelection.base natEulerTable)) k z' *
              inst2 (WeightedSelection.base natEulerTable) k z') *
            (A (two + k) * pBt (succ (succ k)))).eqTrans
        (congrMul (prod_succ' _ k z').eqSymm hA.eqSymm)
    exact hL.eqTrans ((congrMul ih hstep).eqTrans hR)

-- ============================================================================
-- Section 2: Monotonicity of `A / Dn` and unconditional dyadic lower bounds
-- ============================================================================

/-- `dBt y ≤ pBt y` unconditionally (with equality at non-primes and `p - 1 ≤ p` at primes). -/
theorem dBt_le_pBt (y : PTm n) : Γ ⊢[PRAAx] le (dBt y) (pBt y) :=
  .orE (isP_01 y)
    (le_congr (dBt_zero Prf.hyp0).eqSymm (pBt_zero Prf.hyp0).eqSymm (le_refl one))
    (le_congr (dBt_one Prf.hyp0).eqSymm (pBt_one Prf.hyp0).eqSymm
      (le_congr (.eqRefl (pred y)) (prime_eq_succ_pred (prime_of_isP Prf.hyp0)).eqSymm
        (le_succ_self (pred y))))

private theorem A_mul_Dn_add (M d : PTm n) :
    Γ ⊢[PRAAx] le (A M * Dn (M + d)) (A (M + d) * Dn M) := by
  ipra_induct d using [subst_le, subst_ap2, PTm.subst_add, PTm.subst_mul, PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  · exact le_congr
      (congrMul (.eqRefl _) (congrAp2 (prodF PowerCleared.dB) (add_zero M) (.eqRefl zero))).eqSymm
      (congrMul (congrAp2 (prodF PowerCleared.pB) (add_zero M) (.eqRefl zero)) (.eqRefl _)).eqSymm
      (le_refl _)
  · ipra_step [ih] using [subst_le, subst_ap2, PTm.subst_add, PTm.subst_mul, PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero]
    ipra_scope j _ Δ shifting [M]
    have hD : Δ ⊢[PRAAx] Dn (M' + succ j) ≐ Dn (M' + j) * dBt (M' + j) :=
      (congrAp2 (prodF PowerCleared.dB) (add_succ M' j) (.eqRefl zero)).eqTrans (Dn_succ (M' + j))
    have hA : Δ ⊢[PRAAx] A (M' + succ j) ≐ A (M' + j) * pBt (M' + j) :=
      (congrAp2 (prodF PowerCleared.pB) (add_succ M' j) (.eqRefl zero)).eqTrans (A_succ (M' + j))
    exact le_congr
      ((congrMul (.eqRefl _) hD).eqTrans (mul_assoc _ _ _).eqSymm).eqSymm
      ((congrMul hA (.eqRefl _)).eqTrans
        (show Δ ⊢[PRAAx] (A (M' + j) * pBt (M' + j)) * Dn M' ≐
          (A (M' + j) * Dn M') * pBt (M' + j) by ipra_ring)).eqSymm
      (Common.mul_le_mul ih (dBt_le_pBt (M' + j)))

/-- Monotonicity of `A / Dn`: for `M₁ ≤ M₂`, `A M₁ · Dn M₂ ≤ A M₂ · Dn M₁`. -/
theorem A_mul_Dn_mono {M₁ M₂ : PTm n} (h : Γ ⊢[PRAAx] le M₁ M₂) :
    Γ ⊢[PRAAx] le (A M₁ * Dn M₂) (A M₂ * Dn M₁) :=
  le_congr
    (congrMul (.eqRefl _) (congrAp2 (prodF PowerCleared.dB) (eq_add_of_le h).eqSymm (.eqRefl zero)))
    (congrMul (congrAp2 (prodF PowerCleared.pB) (eq_add_of_le h).eqSymm (.eqRefl zero)) (.eqRefl _))
    (A_mul_Dn_add M₁ (monus M₂ M₁))

/-- **Unconditional dyadic Euler-product lower bound in iPRA**:
`(2 + t) · DenE (2^t) ≤ 2 · ProdP (2^t)`. -/
theorem dyadic_euler_product_lower (t : PTm n) :
    Γ ⊢[PRAAx] le ((two + t) * DenE (pw two t)) (two * ProdP (pw two t)) := by
  let N := pw two t
  let F := fact N
  have hF_pos : Γ ⊢[PRAAx] le one F := Common.one_le_of_pos (fact_pos N)
  have hdvd : Γ ⊢[PRAAx] dvd N F :=
    dvd_congr_left (pw2_pos t).eqSymm
      (dvd_fact (d' := pred N) (le_congr (pw2_pos t) (.eqRefl N) (le_refl N)))
  have h1 := mul_le_mul_right (DenE N) (dyadic hdvd)
  have h2 := mul_le_mul_left (Γ := Γ) two (euler_domination N F)
  have hchain := le_trans h1
    (le_congr
      (show Γ ⊢[PRAAx] two * (Harmonic.S N F * DenE N) ≐ two * Harmonic.S N F * DenE N by ipra_ring)
      (.eqRefl _) h2)
  exact Common.mul_cancel_le hF_pos
    (le_congr
      (show Γ ⊢[PRAAx] (two + t) * F * DenE N ≐ F * ((two + t) * DenE N) by ipra_ring)
      (show Γ ⊢[PRAAx] two * (F * ProdP N) ≐ F * (two * ProdP N) by ipra_ring)
      hchain)

/-- Unconditional dyadic lower bound on `natPrimeSelector`'s Euler weight:
for `2 ≤ E` and `2^E ≤ 2 + N`, `(E + 1) · denominator(N) ≤ 2 · weight(N)`. -/
theorem natPrime_weight_dyadic_lower {E N : PTm n} (z : PTm n)
    (hE : Γ ⊢[PRAAx] le two E) (hN : Γ ⊢[PRAAx] le (pw two E) (two + N)) :
    Γ ⊢[PRAAx]
      le (succ E * ap2 (prodF (WeightedSelection.base natEulerTable)) N z)
         (two * ap2 (prodF (WeightedSelection.factor natEulerTable natPrimeSelector)) N z) := by
  let t := pred E
  let M₁ := succ (pw two t)
  let M₂ := two + N
  have hE_eq : Γ ⊢[PRAAx] E ≐ succ t := Common.pos_of_one_le (le_trans one_le_two_np hE)
  have h2t : Γ ⊢[PRAAx] two + t ≐ succ E :=
    (two_add t).eqTrans (congrSucc hE_eq.eqSymm)
  have hM₁_le : Γ ⊢[PRAAx] le M₁ M₂ := by
    have hpow : Γ ⊢[PRAAx] pw two E ≐ two * pw two t :=
      ((Combinatorics.BinomialTheorem.congrPw (.eqRefl two) hE_eq).eqTrans (pw_succ two t)).eqTrans
        (mul_comm (pw two t) two)
    have h2_le : Γ ⊢[PRAAx] le two (pw two t) := by
      have ht1 : Γ ⊢[PRAAx] le one t :=
        le_of_add_le_add_right
          (le_congr
            ((add_succ one zero).eqTrans (congrSucc (add_zero one))).eqSymm
            (hE_eq.eqTrans (succ_eq_add_one t)) hE)
      have ht_eq : Γ ⊢[PRAAx] t ≐ succ (pred t) := Common.pos_of_one_le ht1
      have hp : Γ ⊢[PRAAx] pw two t ≐ two * pw two (pred t) :=
        ((Combinatorics.BinomialTheorem.congrPw (.eqRefl two) ht_eq).eqTrans
          (pw_succ two (pred t))).eqTrans (mul_comm _ two)
      exact le_congr (Common.mul_one_right two) hp.eqSymm
        (mul_le_mul_left two (pw_one_le one_le_two_np (pred t)))
    have hM1_pow : Γ ⊢[PRAAx] le M₁ (pw two E) :=
      le_congr (succ_eq_add_one (pw two t)).eqSymm
        (hpow.eqTrans (by ipra_ring : Γ ⊢[PRAAx] two * pw two t ≐ pw two t + pw two t)).eqSymm
        (add_le_add_left (pw two t) (le_trans one_le_two_np h2_le))
    exact le_trans hM1_pow hN
  have hdy := le_congr (congrMul h2t (.eqRefl _)) (.eqRefl _) (dyadic_euler_product_lower t)
  have hmono := A_mul_Dn_mono hM₁_le
  have hDn1_pos : Γ ⊢[PRAAx] le one (Dn M₁) := Common.one_le_of_pos (Dn_pos M₁)
  have hDn2_pos : Γ ⊢[PRAAx] le one (Dn M₂) := Common.one_le_of_pos (Dn_pos M₂)
  have hAD2 : Γ ⊢[PRAAx] le (succ E * Dn M₂) (two * A M₂) :=
    Common.mul_cancel_le hDn1_pos
      (le_trans
        (le_congr
          (show Γ ⊢[PRAAx] succ E * Dn M₁ * Dn M₂ ≐ Dn M₁ * (succ E * Dn M₂) by ipra_ring)
          (show Γ ⊢[PRAAx] two * A M₁ * Dn M₂ ≐ two * (A M₁ * Dn M₂) by ipra_ring)
          (mul_le_mul_right (Dn M₂) hdy))
        (le_congr (.eqRefl _)
          (show Γ ⊢[PRAAx] two * (A M₂ * Dn M₁) ≐ Dn M₁ * (two * A M₂) by ipra_ring)
          (mul_le_mul_left two hmono)))
  have hmul := mul_le_mul_left (ap2 (prodF (WeightedSelection.base natEulerTable)) N z) hAD2
  exact Common.mul_cancel_le hDn2_pos
    (le_congr
      (by ipra_ring : Γ ⊢[PRAAx]
        ap2 (prodF (WeightedSelection.base natEulerTable)) N z * (succ E * Dn M₂) ≐
        Dn M₂ * (succ E * ap2 (prodF (WeightedSelection.base natEulerTable)) N z))
      ((show Γ ⊢[PRAAx]
          ap2 (prodF (WeightedSelection.base natEulerTable)) N z * (two * A M₂) ≐
          two * (ap2 (prodF (WeightedSelection.base natEulerTable)) N z * A M₂) by ipra_ring).eqTrans
        ((congrMul (.eqRefl two) (natPrime_weight_mul_Dn_eq N z).eqSymm).eqTrans
          (by ipra_ring : Γ ⊢[PRAAx]
            two * (ap2 (prodF (WeightedSelection.factor natEulerTable natPrimeSelector)) N z * Dn M₂) ≐
            Dn M₂ * (two * ap2 (prodF (WeightedSelection.factor natEulerTable natPrimeSelector)) N z))))
      hmul)

/-- Powered unconditional dyadic lower bound on `natPrimeSelector`'s Euler weight:
for `2 ≤ E`, `1 ≤ m`, and `2^E ≤ 2 + N`,
`E · denominator(N)^m ≤ 2^m · weight(N)^m`. -/
theorem natPrime_weight_pow_dyadic_lower {E N m : PTm n} (z : PTm n)
    (hE : Γ ⊢[PRAAx] le two E) (hm : Γ ⊢[PRAAx] le one m)
    (hN : Γ ⊢[PRAAx] le (pw two E) (two + N)) :
    Γ ⊢[PRAAx]
      le (E * pw (ap2 (prodF (WeightedSelection.base natEulerTable)) N z) m)
         (pw two m * pw (ap2 (prodF (WeightedSelection.factor natEulerTable natPrimeSelector)) N z) m) := by
  have h1 := le_trans (mul_le_mul_right _ (le_succ_self E)) (natPrime_weight_dyadic_lower z hE hN)
  have hpow := le_congr (pw_mul_bases E _ m) (pw_mul_bases two _ m) (pw_le_pw m h1)
  have hE_le_pow : Γ ⊢[PRAAx] le E (pw E m) :=
    le_congr (pw_one E) (.eqRefl _) (pw_le_pw_exp (le_trans one_le_two_np hE) hm)
  exact le_trans (mul_le_mul_right _ hE_le_pow) hpow

/-- Model-point `low_H` bound along `dyadicEulerSchedule` (`E = E₀ + k`). -/
theorem natPrime_dyadicSchedule_low_H {D : PRAModel} {x : D.V} {E₀ k m : PTm 1} (z : PTm 1)
    (hE₀ : le two E₀ ∈ theory D x) (hm : le one m ∈ theory D x) :
    le ((E₀ + k) * pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z) m)
       (pw two m * pw (weight natEulerTable natPrimeSelector (inst2 dyadicEulerSchedule k E₀) z) m)
       ∈ theory D x := by
  ipra_derive [hE₀, hm]
  exact natPrime_weight_pow_dyadic_lower z (le_trans hE₀ (le_add_right E₀ k)) hm
    (le_congr (.eqRefl _) (two_add_dyadicEulerSchedule hE₀).eqSymm (le_refl _))

/-- Model-point `low_H` bound along `geomEulerSchedule` (`E = E₀ · R^k`). -/
theorem natPrime_geomSchedule_low_H {D : PRAModel} {x : D.V} {E₀ R k m : PTm 1} (z : PTm 1)
    (hE₀ : le two E₀ ∈ theory D x) (hR : le two R ∈ theory D x) (hm : le one m ∈ theory D x) :
    le ((E₀ * pw R k) *
          pw (denominator natEulerTable (inst2 geomEulerSchedule k (pairT E₀ R)) z) m)
       (pw two m *
          pw (weight natEulerTable natPrimeSelector (inst2 geomEulerSchedule k (pairT E₀ R)) z) m)
       ∈ theory D x := by
  ipra_derive [hE₀, hR, hm]
  have hE : _ ⊢[PRAAx] le two (E₀ * pw R k) :=
    le_congr (Common.mul_one_right two) (.eqRefl _)
      (Common.mul_le_mul hE₀ (pw_one_le (le_trans one_le_two_np hR) k))
  exact natPrime_weight_pow_dyadic_lower z hE hm
    (le_congr (.eqRefl _) (two_add_geomEulerSchedule hE₀ hR).eqSymm (le_refl _))

-- ============================================================================
-- Section 3: Geometric-shell bounds with `H = natPrimeSelector`
-- ============================================================================

/-- **Zero-`hdoub`, zero-`low_H` geometric-shell bound into `remaining`**:
instantiates `geomShell_uniform_mertens_le_remaining` at `H := natPrimeSelector`
and `A₁ := pw two m`, discharging `hA₁` and `low_H` unconditionally via
`EulerDomination`! -/
theorem geomShell_natPrime_uniform_le_remaining {D : PRAModel} {x : D.V}
    (Sel G B : PTm 2) {X Y E₀ S A₀ B₀ B₁ z w m : PTm 1}
    (hx : le one X ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hm : le one m ∈ theory D x)
    (hA₀ : le one A₀ ∈ theory D x)
    (hB₀ : le one B₀ ∈ theory D x) (hB₁ : le one B₁ ∈ theory D x)
    (hSY : le (pw two (E₀ * pw (autoGeomRatio A₀ (pw two m) B₀ B₁) S)) (succ Y) ∈ theory D x)
    (cover_prime : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 geomEulerSchedule (succ k) (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) ∈ theory D x →
        le (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) i ∈ theory D x →
        (isP (succ (succ i)) ≐ one) ∈ theory D x →
        selected D x Sel i z ∨ selected D x G i z)
    (up_H : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable natPrimeSelector
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) z) m)
         (B₀ * (E₀ * pw (autoGeomRatio A₀ (pw two m) B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) z) m) ∈ theory D x)
    (up_S : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) z) (two * m))
         (B₁ * (E₀ * pw (autoGeomRatio A₀ (pw two m) B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) z) (two * m)) ∈ theory D x)
    (low_S : ∀ k, le k S ∈ theory D x →
      le ((E₀ * pw (autoGeomRatio A₀ (pw two m) B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) z) (two * m))
         (A₀ * pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) z) (two * m)) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) ∈ theory D x →
      selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw two (geomShellGainSum X Y E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁) S))
      (remaining B X Y X w) ∈ theory D x := by
  have hA₁ : le one (pw two m) ∈ theory D x := of_derivation .nil (pw_one_le one_le_two_np m)
  have hR : le two (autoGeomRatio A₀ (pw two m) B₀ B₁) ∈ theory D x := by
    ipra_derive [hA₀, hA₁, hB₀, hB₁]
    exact autoGeomRatio_ge_two hA₀ hA₁ hB₀ hB₁
  exact geomShell_uniform_mertens_le_remaining
    natPrimeSelector Sel G B hx hE₀ hA₀ hA₁ hB₀ hB₁ hSY
    (fun k hk i hi hge hsel =>
      cover_prime k hk i hi hge ((selected_natPrimeSelector_iff i z).mp hsel))
    (fun k _ => natPrime_geomSchedule_low_H z hE₀ hR hm)
    up_H up_S low_S hB_pos hB_sel

/-- Projection of `geomShell_natPrime_uniform_le_remaining` into
`projectedProduct w_prog primeOnlyProfile X Y z_w`. -/
theorem geomShell_natPrime_uniform_le_projected_prime {D : PRAModel} {x : D.V}
    (w_prog Sel G : PTm 2) {X Y E₀ S A₀ B₀ B₁ z z_w m : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hm : le one m ∈ theory D x)
    (hA₀ : le one A₀ ∈ theory D x)
    (hB₀ : le one B₀ ∈ theory D x) (hB₁ : le one B₁ ∈ theory D x)
    (hSY : le (pw two (E₀ * pw (autoGeomRatio A₀ (pw two m) B₀ B₁) S)) (succ Y) ∈ theory D x)
    (cover_prime : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 geomEulerSchedule (succ k) (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) ∈ theory D x →
        le (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) i ∈ theory D x →
        (isP (succ (succ i)) ≐ one) ∈ theory D x →
        selected D x Sel i z ∨ selected D x G i z)
    (up_H : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable natPrimeSelector
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) z) m)
         (B₀ * (E₀ * pw (autoGeomRatio A₀ (pw two m) B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) z) m) ∈ theory D x)
    (up_S : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) z) (two * m))
         (B₁ * (E₀ * pw (autoGeomRatio A₀ (pw two m) B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) z) (two * m)) ∈ theory D x)
    (low_S : ∀ k, le k S ∈ theory D x →
      le ((E₀ * pw (autoGeomRatio A₀ (pw two m) B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) z) (two * m))
         (A₀ * pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) z) (two * m)) ∈ theory D x)
    (h_G_prime : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) ∈ theory D x →
      selected D x G i z → (isP (succ (succ i)) ≐ one) ∈ theory D x)
    (h_weight : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) ∈ theory D x →
      selected D x G i z → le (two * m) (inst2 w_prog (succ i) z_w) ∈ theory D x) :
    le (pw two (geomShellGainSum X Y E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁) S))
      (projectedProduct w_prog primeOnlyProfile X Y z_w) ∈ theory D x := by
  have hrem := geomShell_natPrime_uniform_le_remaining
    Sel G (weightedPrimeBase w_prog) hx hE₀ hm hA₀ hB₀ hB₁ hSY
    cover_prime up_H up_S low_S
    (fun j _ => of_derivation .nil (weightedPrimeBase_pos w_prog j z_w))
    (fun i hi hsel => by
      have hp := h_G_prime i hi hsel
      have hw := h_weight i hi hsel
      ipra_derive [hp, hw]
      exact weightedPrimeBase_sel_lower w_prog hp hw)
  ipra_derive [hrem, hx, hxy]
  exact le_congr (.eqRefl _)
    ((product_layers (weightedPrimeBase w_prog) X Y z_w hx hxy).eqTrans
      (weighted_prime_product_layers w_prog X Y z_w hx hxy).eqSymm)
    hrem

/-- Direct derivation of `ReciprocalWindow.weightedProductBound` with
`H := natPrimeSelector` (`hdoub`, `low_H`, `hA₁` all eliminated unconditionally). -/
theorem weightedProductBound_of_geomShell_natPrime {D : PRAModel} {x : D.V}
    (w_prog Sel G : PTm 2) {X Y E₀ S A₀ B₀ B₁ z z_w m a m_rank : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hm : le one m ∈ theory D x)
    (hA₀ : le one A₀ ∈ theory D x)
    (hB₀ : le one B₀ ∈ theory D x) (hB₁ : le one B₁ ∈ theory D x)
    (hSY : le (pw two (E₀ * pw (autoGeomRatio A₀ (pw two m) B₀ B₁) S)) (succ Y) ∈ theory D x)
    (cover_prime : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 geomEulerSchedule (succ k) (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) ∈ theory D x →
        le (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) i ∈ theory D x →
        (isP (succ (succ i)) ≐ one) ∈ theory D x →
        selected D x Sel i z ∨ selected D x G i z)
    (up_H : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable natPrimeSelector
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) z) m)
         (B₀ * (E₀ * pw (autoGeomRatio A₀ (pw two m) B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) z) m) ∈ theory D x)
    (up_S : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) z) (two * m))
         (B₁ * (E₀ * pw (autoGeomRatio A₀ (pw two m) B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) z) (two * m)) ∈ theory D x)
    (low_S : ∀ k, le k S ∈ theory D x →
      le ((E₀ * pw (autoGeomRatio A₀ (pw two m) B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) z) (two * m))
         (A₀ * pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) z) (two * m)) ∈ theory D x)
    (h_G_prime : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) ∈ theory D x →
      selected D x G i z → (isP (succ (succ i)) ≐ one) ∈ theory D x)
    (h_weight : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁))) ∈ theory D x →
      selected D x G i z → le (two * m) (inst2 w_prog (succ i) z_w) ∈ theory D x)
    (hcov : le (pw Y (X * Y))
      (pw X (X * Y) *
        pw two (geomShellGainSum X Y E₀ (autoGeomRatio A₀ (pw two m) B₀ B₁) S +
          allowance m_rank Y a)) ∈ theory D x) :
    weightedProductBound w_prog X Y z_w a m_rank ∈ theory D x := by
  have hA₁ : le one (pw two m) ∈ theory D x := of_derivation .nil (pw_one_le one_le_two_np m)
  have hR : le two (autoGeomRatio A₀ (pw two m) B₀ B₁) ∈ theory D x := by
    ipra_derive [hA₀, hA₁, hB₀, hB₁]
    exact autoGeomRatio_ge_two hA₀ hA₁ hB₀ hB₁
  exact weightedProductBound_of_geomShell_uniform_mertens
    w_prog natPrimeSelector Sel G hx hxy hE₀ hA₀ hA₁ hB₀ hB₁ hSY
    (fun k hk i hi hge hsel =>
      cover_prime k hk i hi hge ((selected_natPrimeSelector_iff i z).mp hsel))
    (fun k _ => natPrime_geomSchedule_low_H z hE₀ hR hm)
    up_H up_S low_S h_G_prime h_weight hcov

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
