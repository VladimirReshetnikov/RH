import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.EulerProduct
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiDouble
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderEulerLower
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.NatPrimeEulerDominationBounds
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.VolumeBracketSplitPrimeBounds
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.QuadraticTwistWindowProductBounds
import IPRADerivations.Core.ParityArith
import IPRADerivations.Foundations.GeneratedModels.PrefixWeightExtension
import IPRADerivations.Foundations.GeneratedModels.SelectionMultiplicity

/-! # Split-prime and maximal-order lower-bound bridges into `twistedPrimeBase`

Connects unconditional Euler domination (`q = 1, 2`), parity-doubling transfer (`q ↦ 2q`),
`MaximalOrderEulerLower.OrderProgram.euler_lower`, and `VolumeBracketSplitPrimeBounds`
directly to `QuadraticTwistWindowProductBounds` (zero `GRH/` or `Riemann/` imports):

1. **Section 1**: Unconditional `low_H` for `q = 1` and `q = 2`, plus odd-modulus
   parity-doubling transfer `q ↦ 2q` for both `phi` and `modOnePrimeSelector` weights
   in pure embedded iPRA (`Γ ⊢[PRAAx]`).
2. **Section 2**: Unconditional quadratic-nonresidue window layer lower bounds at
   `q = 1` and `q = 2` (both model-level and pure embedded iPRA `Γ ⊢[PRAAx]` via
   `ModelCompleteness.pra_of_models`).
3. **Section 3**: Arbitrary-modulus lower-only bridges from
   `OrderProgram.euler_lower` and `VolumeBracketSplitPrimeBounds` into
   `quadTwist_singleWindow_le_layers` and `quadTwist_geomShell_le_layers`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open BinaryDamping (sorted unitWeight surfaceLowerConst)
open CloseExtrema (close)
open FactorVector (subst_isP)
open GeneratedModels (theory of_derivation mem_or_iff)
open LatticeCount (surface)
open ModelCompleteness (PRAModel pra_of_models)
open NaturalHistogram (count boundedCopies)
open Primes (prime)
open ReciprocalSquareProduct (admissible)
open ReciprocalWindow (width layer layerInput)
open Totient (phi)
open Valuation (isP isP_01 prime_of_isP isP_of_prime)
open WeightedSelection (base denominator weight selected restrictTo restrict_iff weight_restrict)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Local arithmetic, parity, and substitution helpers
-- ============================================================================

private theorem one_le_two_sb : Γ ⊢[PRAAx] le one two := le_succ_self one

private theorem le_of_succ_le_succ_sb {a b : PTm n} (h : Γ ⊢[PRAAx] le (succ a) (succ b)) :
    Γ ⊢[PRAAx] le a b :=
  (succ_monus_succ a b).eqSymm.eqTrans h

private theorem rem_two_cases_sb (j : PTm n) :
    Γ ⊢[PRAAx] (rem j two ≐ zero) ⋎ (rem j two ≐ one) := by
  have hlt : Γ ⊢[PRAAx] lt (rem j two) two :=
    (div_mod_at (x := j) PhiDouble.two_pos').andE₂
  refine .orE (zero_or_succ (rem j two)) (.orI₁ Prf.hyp0) (.orI₂ ?_)
  have h0 : ((rem j two ≐ succ (pred (rem j two))) :: Γ) ⊢[PRAAx] le (pred (rem j two)) zero :=
    le_of_succ_le_succ_sb (le_of_succ_le_succ_sb (le_congr (congrSucc Prf.hyp0) (.eqRefl two) hlt.wk))
  exact Prf.hyp0.eqTrans (congrSucc ((monus_zero _).eqSymm.eqTrans h0))

private theorem rem_one_eq_zero_sb (a : PTm n) : Γ ⊢[PRAAx] rem a one ≐ zero :=
  Division.rem_by_one a

private theorem rem_one_of_two_le_sb {m : PTm n} (hm : Γ ⊢[PRAAx] le two m) :
    Γ ⊢[PRAAx] rem one m ≐ one :=
  (div_mod_unique_at (Common.pos_of_one_le (le_trans one_le_two_sb hm))
    (q := zero) (by ipra_ring) hm).andE₂

private theorem odd_of_prime_succ_succ_succ {j : PTm n}
    (hp : Γ ⊢[PRAAx] prime (succ (succ (succ j)))) :
    Γ ⊢[PRAAx] rem (succ (succ (succ j))) two ≐ one := by
  refine .orE (rem_two_cases_sb (succ (succ (succ j)))) ?_ Prf.hyp0
  have heq : ((rem (succ (succ (succ j))) two ≐ zero) :: Γ) ⊢[PRAAx]
      two ≐ succ (succ (succ j)) :=
    prime_eq_of_dvd hp.wk (le_refl two) Prf.hyp0
  have hbad : ((rem (succ (succ (succ j))) two ≐ zero) :: Γ) ⊢[PRAAx] zero ≐ succ j :=
    (pred_succ zero).eqSymm.eqTrans
      ((congrPred ((pred_succ one).eqSymm.eqTrans (congrPred heq))).eqTrans
        ((congrPred (pred_succ _)).eqTrans (pred_succ _)))
  exact .botE _ (succ_ne_zero hbad.eqSymm)

private theorem factor_one_le_sb (U G : PTm 2) (i z : PTm n) :
    Γ ⊢[PRAAx] le one (inst2 (WeightedSelection.factor U G) i z) := by
  simp only [WeightedSelection.factor, WeightedSelection.base, inst2, PTm.subst_add,
    ConciseIPRA.PTm.subst_succ]
  exact le_trans (Common.one_le_succ _) (le_add_right _ _)

private theorem factor_natEuler_zero_le_two (G : PTm 2) (z : PTm n) :
    Γ ⊢[PRAAx] le (inst2 (WeightedSelection.factor natEulerTable G) zero z) two := by
  simp only [WeightedSelection.factor, WeightedSelection.base, natEulerTable, inst2, PTm.subst_add,
    subst_eqb, Syn.subst_var, Matrix.cons_val_zero, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] one + one ≐ two)
    (add_le_add_left one (Common.eqb_le_one _ _))

private theorem factor_natEuler_at_sb (G : PTm 2) (i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (WeightedSelection.factor natEulerTable G) i z ≐
      succ i + eqb (inst2 G i z) zero := by
  simp only [WeightedSelection.factor, WeightedSelection.base, natEulerTable, inst2, PTm.subst_add,
    subst_eqb, Syn.subst_var, Matrix.cons_val_zero, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact .eqRefl _

private theorem subst_par_sb {m : ℕ} (σ : Fin n → PTm m) (a : PTm n) :
    Syn.subst σ (par a) = par (Syn.subst σ a) := by
  simp only [par, subst_ap1]

private theorem subst_isP_eq_one_sb {m : ℕ} (σ : Fin n → PTm m) (a : PTm n) :
    (isP a ≐ one).subst σ = (isP (Syn.subst σ a) ≐ one) := by
  rw [Fm.subst_eq, subst_isP, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_two_sb {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (two : PTm n) = two := by
  simp only [two, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_four_sb {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (num 4 : PTm n) = num 4 := by
  simp only [num, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_phi_sb {m : ℕ} (σ : Fin n → PTm m) (q : PTm n) :
    Syn.subst σ (phi q) = phi (Syn.subst σ q) := by
  simp only [phi, subst_ap2]

private theorem subst_width_sb {m : ℕ} (σ : Fin n → PTm m) (X Y j : PTm n) :
    Syn.subst σ (width X Y j) = width (Syn.subst σ X) (Syn.subst σ Y) (Syn.subst σ j) := by
  simp only [width, quo, RangeMaximum.maxT, PTm.subst_monus, PTm.subst_add, PTm.subst_mul, subst_ap2]

private theorem subst_layerInput_sb {m : ℕ} (σ : Fin n → PTm m) (X Y z : PTm n) :
    Syn.subst σ (layerInput X Y z) =
      layerInput (Syn.subst σ X) (Syn.subst σ Y) (Syn.subst σ z) := by
  simp only [layerInput, subst_pairT]

private theorem subst_modOneMertensConst_sb {m : ℕ} (σ : Fin n → PTm m) (q : PTm n) :
    Syn.subst σ (modOneMertensConst q) = modOneMertensConst (Syn.subst σ q) := by
  simp only [modOneMertensConst, coprimeMertensConst, coefficient,
    Analysis.RationalFiniteSum.dyadicCost, pw, subst_ap2, PTm.subst_mul, PTm.subst_add,
    PTm.subst_succ, ConciseIPRA.PTm.subst_zero, one, two, num]

private theorem subst_quadTwistMertensConst_sb {m : ℕ} (σ : Fin n → PTm m) (q dq : PTm n) :
    Syn.subst σ (quadTwistMertensConst q dq) =
      quadTwistMertensConst (Syn.subst σ q) (Syn.subst σ dq) := by
  simp only [quadTwistMertensConst, coprimeMertensConst, coefficient,
    Analysis.RationalFiniteSum.dyadicCost, pw, subst_ap2, PTm.subst_mul, PTm.subst_add,
    PTm.subst_succ, ConciseIPRA.PTm.subst_zero, one, two, num]

private theorem subst_pw_sb {m : ℕ} (σ : Fin n → PTm m) (a b : PTm n) :
    Syn.subst σ (pw a b) = pw (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [pw, subst_ap2]

private theorem subst_prod_layer_sb {m : ℕ} (σ : Fin n → PTm m) (a b : PTm n) :
    Syn.subst σ (ap2 (prodF (layer twistedPrimeBase)) a b) =
      ap2 (prodF (layer twistedPrimeBase)) (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [subst_ap2]

private theorem congr_quadTwistMertensConst_sb {q d₁ d₂ : PTm n}
    (hd : Γ ⊢[PRAAx] d₁ ≐ d₂) :
    Γ ⊢[PRAAx] quadTwistMertensConst q d₁ ≐ quadTwistMertensConst q d₂ := by
  unfold quadTwistMertensConst coprimeMertensConst coefficient
    Analysis.RationalFiniteSum.dyadicCost
  have hqd : Γ ⊢[PRAAx] q * d₁ ≐ q * d₂ := congrMul (.eqRefl q) hd
  exact congrMul (.eqRefl _)
    (Combinatorics.BinomialTheorem.congrPw
      (congrMul (.eqRefl _)
        (congrAdd
          (congrAdd (congrMul hqd hqd)
            (congrMul (.eqRefl two) (congrMul (.eqRefl one) hqd)))
          (.eqRefl _)))
      (.eqRefl _))

private theorem gcd_one_left_sb (d : PTm n) : Γ ⊢[PRAAx] gcd one d ≐ one := by
  have hdvd : Γ ⊢[PRAAx] dvd (gcd one d) one := (Gcd.gcd_dvd_all one d).andE₁
  have hle : Γ ⊢[PRAAx] le (gcd one d) one := dvd_le_of_pos hdvd (Common.succ_pos zero)
  refine .orE (zero_or_succ (gcd one d)) ?_ ?_
  · have hrem : ((gcd one d ≐ zero) :: Γ) ⊢[PRAAx] rem one (gcd one d) ≐ zero := hdvd.wk
    have h1 : ((gcd one d ≐ zero) :: Γ) ⊢[PRAAx] one ≐ zero :=
      (Division.rem_by_zero one).eqSymm.eqTrans
        ((congrAp2 remF (.eqRefl one) Prf.hyp0.eqSymm).eqTrans hrem)
    exact .botE _ (succ_ne_zero h1)
  · exact le_antisymm hle.wk (le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ _))

private theorem phi_congr_sb {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] phi a ≐ phi b :=
  congrAp2 (sumF Totient.totBody) h h

private theorem coprime_two_of_odd {q : PTm n} (hodd : Γ ⊢[PRAAx] par q ≐ one) :
    Γ ⊢[PRAAx] gcd two q ≐ one :=
  (Gcd.congrGcd (.eqRefl two) (odd_of hodd)).eqTrans (PhiDouble.odd_cop (half q))

private theorem phi_two_mul_odd {q : PTm n} (hodd : Γ ⊢[PRAAx] par q ≐ one) :
    Γ ⊢[PRAAx] phi (two * q) ≐ phi q :=
  (phi_congr_sb (congrMul (.eqRefl two) (odd_of hodd))).eqTrans
    ((PhiDouble.phi_double_odd_at (half q)).eqTrans (phi_congr_sb (odd_of hodd).eqSymm))

private theorem le_trans_eq_sb {a b c : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) (hle : Γ ⊢[PRAAx] le b c) :
    Γ ⊢[PRAAx] le a c :=
  le_congr h.eqSymm (.eqRefl c) hle

private theorem le_step_zero_of_prod {F G : PTm 2} {z w : PTm n} :
    Γ ⊢[PRAAx]
      le (ap2 (prodF (WeightedSelection.factor natEulerTable F)) (succ zero) z)
         (two * ap2 (prodF (WeightedSelection.factor natEulerTable G)) (succ zero) w) := by
  have hL : Γ ⊢[PRAAx]
      ap2 (prodF (WeightedSelection.factor natEulerTable F)) (succ zero) z ≐
      inst2 (WeightedSelection.factor natEulerTable F) zero z :=
    (prod_succ' _ zero z).eqTrans ((congrMul (prod_zero _ z) (.eqRefl _)).eqTrans (one_mul _))
  have hR : Γ ⊢[PRAAx]
      two * ap2 (prodF (WeightedSelection.factor natEulerTable G)) (succ zero) w ≐
      two * inst2 (WeightedSelection.factor natEulerTable G) zero w :=
    congrMul (.eqRefl two)
      ((prod_succ' _ zero w).eqTrans ((congrMul (prod_zero _ w) (.eqRefl _)).eqTrans (one_mul _)))
  exact le_congr hL.eqSymm hR.eqSymm
    (le_trans (factor_natEuler_zero_le_two F z)
      (le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two (factor_one_le_sb _ G zero w))))

-- ============================================================================
-- Section 1: Unconditional `low_H` for `q = 1, 2` and `q ↦ 2q` transfer
-- ============================================================================

/-- At modulus `q = 1`, `modOnePrimeSelector` agrees identically with `natPrimeSelector`. -/
theorem modOnePrime_weight_one_eq_natPrime (N z : PTm n) :
    Γ ⊢[PRAAx]
      ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) N one ≐
      ap2 (prodF (WeightedSelection.factor natEulerTable natPrimeSelector)) N z := by
  ipra_induct N using [subst_ap2, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  · exact (prod_zero _ one).eqTrans (prod_zero _ z).eqSymm
  · ipra_step [ih] using [subst_ap2, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    ipra_scope i _ Δ shifting [z]
    have hsel : Δ ⊢[PRAAx] inst2 modOnePrimeSelector i one ≐ inst2 natPrimeSelector i z' := by
      rw [modOnePrimeSelector_at i one]
      have hrem : Δ ⊢[PRAAx] eqb (rem (succ (succ i)) one) (rem one one) ≐ one :=
        eqb_of_eq ((rem_one_eq_zero_sb (succ (succ i))).eqTrans (rem_one_eq_zero_sb one).eqSymm)
      exact (congrMonus (.eqRefl one) ((congrMul (.eqRefl _) hrem).eqTrans (Common.mul_one_right _))).eqTrans
        (natPrimeSelector_at i z').eqSymm
    have hfac : Δ ⊢[PRAAx]
        inst2 (WeightedSelection.factor natEulerTable modOnePrimeSelector) i one ≐
        inst2 (WeightedSelection.factor natEulerTable natPrimeSelector) i z' :=
      (factor_natEuler_at_sb modOnePrimeSelector i one).eqTrans
        ((congrAdd (.eqRefl (succ i)) (Common.congrEqb hsel (.eqRefl zero))).eqTrans
          (factor_natEuler_at_sb natPrimeSelector i z').eqSymm)
    exact (prod_succ' _ i one).eqTrans ((congrMul ih hfac).eqTrans (prod_succ' _ i z').eqSymm)

/-- Unconditional `low_H` for `modOnePrimeSelector` at `q = 1` with constant `A₁ = 2`. -/
theorem modOnePrime_low_H_one {E N : PTm n}
    (hE : Γ ⊢[PRAAx] le two E) (hN : Γ ⊢[PRAAx] le (pw two E) (two + N)) :
    Γ ⊢[PRAAx]
      le (E * pw (ap2 (prodF (base natEulerTable)) N one) (phi one))
         (two * pw (ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) N one) (phi one)) := by
  have hbase := le_trans (mul_le_mul_right _ (le_succ_self E)) (natPrime_weight_dyadic_lower one hE hN)
  have h1 : Γ ⊢[PRAAx]
      le (E * ap2 (prodF (base natEulerTable)) N one)
         (two * ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) N one) :=
    le_congr (.eqRefl _)
      (congrMul (.eqRefl two) (modOnePrime_weight_one_eq_natPrime N one).eqSymm) hbase
  exact le_congr
    (congrMul (.eqRefl E)
      ((Combinatorics.BinomialTheorem.congrPw (.eqRefl _) EulerProduct.phi_one).eqTrans (pw_one _)).eqSymm)
    (congrMul (.eqRefl two)
      ((Combinatorics.BinomialTheorem.congrPw (.eqRefl _) EulerProduct.phi_one).eqTrans (pw_one _)).eqSymm)
    h1

/-- Every odd prime contributes equally to `natPrimeSelector` and `modOnePrimeSelector` at `q = 2`;
only `p = 2` is dropped, costing a factor of at most `2`. -/
theorem natPrime_weight_le_two_mul_modOnePrime_two (N z : PTm n) :
    Γ ⊢[PRAAx]
      le (ap2 (prodF (WeightedSelection.factor natEulerTable natPrimeSelector)) N z)
         (two * ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) N two) := by
  ipra_induct N using [subst_le, subst_ap2, PTm.subst_mul, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  · exact le_congr (prod_zero _ z).eqSymm
      ((congrMul (.eqRefl two) (prod_zero _ two)).eqTrans (Common.mul_one_right two)).eqSymm
      one_le_two_sb
  · ipra_step [ih] using [subst_le, subst_ap2, PTm.subst_mul, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    ipra_scope k _ Δ shifting [z]
    refine .orE (zero_or_succ k) ?_ ?_
    · have hk : (k ≐ zero) :: Δ ⊢[PRAAx] succ k ≐ succ zero := congrSucc Prf.hyp0
      exact le_congr
        (congrAp2 (prodF (WeightedSelection.factor natEulerTable natPrimeSelector)) hk (.eqRefl z')).eqSymm
        (congrMul (.eqRefl two)
          (congrAp2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) hk (.eqRefl two))).eqSymm
        (le_step_zero_of_prod (F := natPrimeSelector) (G := modOnePrimeSelector) (z := z') (w := two))
    · let Δ' := (k ≐ succ (pred k)) :: Δ
      have hsel : Δ' ⊢[PRAAx] inst2 natPrimeSelector k z' ≐ inst2 modOnePrimeSelector k two := by
        rw [modOnePrimeSelector_at k two]
        refine .orE (isP_01 (succ (succ k))) ?_ ?_
        · exact (natPrimeSelector_at k z').eqTrans
            ((congrMonus (.eqRefl one) Prf.hyp0).eqTrans
              (congrMonus (.eqRefl one) ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _))).eqSymm)
        · have hp3 : ((isP (succ (succ k)) ≐ one) :: Δ') ⊢[PRAAx]
              prime (succ (succ (succ (pred k)))) :=
            Valuation.prime_congr (congrSucc (congrSucc Prf.hyp1)) (prime_of_isP Prf.hyp0)
          have hrem : ((isP (succ (succ k)) ≐ one) :: Δ') ⊢[PRAAx]
              eqb (rem (succ (succ k)) two) (rem one two) ≐ one :=
            eqb_of_eq
              ((congrAp2 remF (congrSucc (congrSucc Prf.hyp1)) (.eqRefl two)).eqTrans
                ((odd_of_prime_succ_succ_succ hp3).eqTrans (rem_one_of_two_le_sb (le_refl two)).eqSymm))
          exact (natPrimeSelector_at k z').eqTrans
            ((congrMonus (.eqRefl one) Prf.hyp0).eqTrans
              (congrMonus (.eqRefl one) ((congrMul Prf.hyp0 hrem).eqTrans (one_mul one))).eqSymm)
      have hfac : Δ' ⊢[PRAAx]
          inst2 (WeightedSelection.factor natEulerTable natPrimeSelector) k z' ≐
          inst2 (WeightedSelection.factor natEulerTable modOnePrimeSelector) k two :=
        (factor_natEuler_at_sb natPrimeSelector k z').eqTrans
          ((congrAdd (.eqRefl (succ k)) (Common.congrEqb hsel (.eqRefl zero))).eqTrans
            (factor_natEuler_at_sb modOnePrimeSelector k two).eqSymm)
      exact le_congr (prod_succ' _ k z').eqSymm
        ((mul_assoc two _ _).eqTrans (congrMul (.eqRefl two) (prod_succ' _ k two).eqSymm))
        (Common.mul_le_mul ih.wk (le_congr (.eqRefl _) hfac (le_refl _)))

/-- Unconditional `low_H` for `modOnePrimeSelector` at `q = 2` with constant `A₁ = 4`. -/
theorem modOnePrime_low_H_two {E N : PTm n}
    (hE : Γ ⊢[PRAAx] le two E) (hN : Γ ⊢[PRAAx] le (pw two E) (two + N)) :
    Γ ⊢[PRAAx]
      le (E * pw (ap2 (prodF (base natEulerTable)) N two) (phi two))
         (num 4 * pw (ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) N two) (phi two)) := by
  have hbase := le_trans (mul_le_mul_right _ (le_succ_self E)) (natPrime_weight_dyadic_lower two hE hN)
  have hstep := le_trans hbase
    (le_congr (.eqRefl _)
      ((mul_assoc two two _).eqSymm.eqTrans
        (congrMul (by ipra_ring : Γ ⊢[PRAAx] two * two ≐ num 4) (.eqRefl _)))
      (mul_le_mul_left two (natPrime_weight_le_two_mul_modOnePrime_two N two)))
  exact le_congr
    (congrMul (.eqRefl E)
      ((Combinatorics.BinomialTheorem.congrPw (.eqRefl _) PhiDouble.phi_two).eqTrans (pw_one _)).eqSymm)
    (congrMul (.eqRefl (num 4))
      ((Combinatorics.BinomialTheorem.congrPw (.eqRefl _) PhiDouble.phi_two).eqTrans (pw_one _)).eqSymm)
    hstep

/-- Parity-doubling weight comparison for odd `q ≥ 1`: every odd prime `p ≡ 1 (mod q)` satisfies
`p ≡ 1 (mod 2q)`, so only `p = 2` can be lost, costing a factor of at most `2`. -/
theorem modOnePrime_weight_le_two_mul_double_odd {q : PTm n} (N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hodd : Γ ⊢[PRAAx] par q ≐ one) :
    Γ ⊢[PRAAx]
      le (ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) N q)
         (two * ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) N (two * q)) := by
  have himp : Γ ⊢[PRAAx] (le one q ⋏ (par q ≐ one)) ⟶
      le (ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) N q)
         (two * ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) N (two * q)) := by
    ipra_induct N using [Fm.subst_imp, Fm.subst_and, subst_le, subst_ap2, PTm.subst_mul,
      PTm.subst_succ, ConciseIPRA.PTm.subst_zero, subst_par_sb, subst_two_sb, one]
    · refine .impI ?_
      exact le_congr (prod_zero _ q).eqSymm
        ((congrMul (.eqRefl two) (prod_zero _ (two * q))).eqTrans (Common.mul_one_right two)).eqSymm
        one_le_two_sb
    · ipra_step [ih] using [Fm.subst_imp, Fm.subst_and, subst_le, subst_ap2, PTm.subst_mul,
        PTm.subst_succ, ConciseIPRA.PTm.subst_zero, subst_par_sb, subst_two_sb, one]
      ipra_scope k _ Δ shifting [q]
      refine .impI ?_
      let Δ₀ := (le one q' ⋏ (par q' ≐ one)) :: Δ
      have hq' : Δ₀ ⊢[PRAAx] le one q' := Prf.hyp0.andE₁
      have hodd' : Δ₀ ⊢[PRAAx] par q' ≐ one := Prf.hyp0.andE₂
      have hih : Δ₀ ⊢[PRAAx]
          le (ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) k q')
             (two * ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) k (two * q')) :=
        ih.wk.impE Prf.hyp0
      refine .orE (zero_or_succ k) ?_ ?_
      · have hk : (k ≐ zero) :: Δ₀ ⊢[PRAAx] succ k ≐ succ zero := congrSucc Prf.hyp0
        exact le_congr
          (congrAp2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) hk (.eqRefl q')).eqSymm
          (congrMul (.eqRefl two)
            (congrAp2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) hk (.eqRefl (two * q')))).eqSymm
          (le_step_zero_of_prod (F := modOnePrimeSelector) (G := modOnePrimeSelector) (z := q') (w := two * q'))
      · let Δ' := (k ≐ succ (pred k)) :: Δ₀
        have hsel_le : Δ' ⊢[PRAAx]
            le (eqb (inst2 modOnePrimeSelector k q') zero)
               (eqb (inst2 modOnePrimeSelector k (two * q')) zero) := by
          rw [modOnePrimeSelector_at k q', modOnePrimeSelector_at k (two * q')]
          refine .orE (isP_01 (succ (succ k))) ?_ ?_
          · have h1 : ((isP (succ (succ k)) ≐ zero) :: Δ') ⊢[PRAAx]
                monus one (isP (succ (succ k)) * eqb (rem (succ (succ k)) q') (rem one q')) ≐ one :=
              (congrMonus (.eqRefl one) ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _))).eqTrans
                (monus_zero one)
            exact le_congr
              ((Common.congrEqb h1 (.eqRefl zero)).eqTrans
                DiophantineNumberTheory.ResidueCharacter.eqb_one_zero).eqSymm
              (.eqRefl _) (zero_le _)
          · refine .orE (Common.eqb_zero_or_one (rem (succ (succ k)) q') (rem one q')) ?_ ?_
            · have h1 : ((eqb (rem (succ (succ k)) q') (rem one q') ≐ zero) ::
                  (isP (succ (succ k)) ≐ one) :: Δ') ⊢[PRAAx]
                  monus one (isP (succ (succ k)) * eqb (rem (succ (succ k)) q') (rem one q')) ≐ one :=
                (congrMonus (.eqRefl one) ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _))).eqTrans
                  (monus_zero one)
              exact le_congr
                ((Common.congrEqb h1 (.eqRefl zero)).eqTrans
                  DiophantineNumberTheory.ResidueCharacter.eqb_one_zero).eqSymm
                (.eqRefl _) (zero_le _)
            · let Δ'' := (eqb (rem (succ (succ k)) q') (rem one q') ≐ one) ::
                (isP (succ (succ k)) ≐ one) :: Δ'
              have hrem_eq : Δ'' ⊢[PRAAx] rem (succ (succ k)) q' ≐ rem one q' :=
                Common.eq_of_eqb Prf.hyp0
              have hp3 : Δ'' ⊢[PRAAx] prime (succ (succ (succ (pred k)))) :=
                Valuation.prime_congr (congrSucc (congrSucc Prf.hyp2)) (prime_of_isP Prf.hyp1)
              have hrem2 : Δ'' ⊢[PRAAx] rem (succ (succ k)) two ≐ one :=
                (congrAp2 remF (congrSucc (congrSucc Prf.hyp2)) (.eqRefl two)).eqTrans
                  (odd_of_prime_succ_succ_succ hp3)
              have hrem2q : Δ'' ⊢[PRAAx] rem (succ (succ k)) (two * q') ≐ rem one (two * q') := by
                refine .orE (lt_or_le one q') ?_ ?_
                · have h2q : (lt one q' :: Δ'') ⊢[PRAAx] le two q' := Prf.hyp0
                  have h2_le_2q : (lt one q' :: Δ'') ⊢[PRAAx] le two (two * q') :=
                    le_trans h2q (le_congr (one_mul q') (.eqRefl _) (mul_le_mul_right q' one_le_two_sb))
                  have hpos_q : (lt one q' :: Δ'') ⊢[PRAAx] q' ≐ succ (pred q') :=
                    Common.pos_of_one_le (le_trans one_le_two_sb h2q)
                  have hpos_2q : (lt one q' :: Δ'') ⊢[PRAAx] two * q' ≐ succ (pred (two * q')) :=
                    Common.pos_of_one_le (le_trans one_le_two_sb h2_le_2q)
                  have hrem1q : (lt one q' :: Δ'') ⊢[PRAAx] rem (succ (succ k)) q' ≐ one :=
                    hrem_eq.wk.eqTrans (rem_one_of_two_le_sb h2q)
                  have hdvd_q : (lt one q' :: Δ'') ⊢[PRAAx] dvd q' (succ k) := by
                    have hdm := (div_mod_at (x := succ (succ k)) hpos_q).andE₁
                    have hadd : (lt one q' :: Δ'') ⊢[PRAAx] succ (q' * quo (succ (succ k)) q') ≐ succ (succ k) :=
                      (succ_eq_add_one _).eqTrans ((congrAdd (.eqRefl _) hrem1q).eqSymm.eqTrans hdm.eqSymm)
                    exact (div_mod_unique_at hpos_q (q := quo (succ (succ k)) q') (r := zero)
                      ((congrAdd (pred_succ _).eqSymm (.eqRefl zero)).eqTrans
                        ((congrAdd (.eqRefl _) (.eqRefl zero)).eqTrans
                          ((add_zero _).eqTrans ((congrPred hadd).eqTrans (pred_succ _))))).eqSymm
                      (le_congr (.eqRefl one) hpos_q.eqSymm (Common.one_le_succ _))).andE₂
                  have hdvd_2 : (lt one q' :: Δ'') ⊢[PRAAx] quo (succ (succ k)) two * two ≐ succ k := by
                    have hdm := (div_mod_at (Γ := lt one q' :: Δ'') (x := succ (succ k)) PhiDouble.two_pos').andE₁
                    have hadd : (lt one q' :: Δ'') ⊢[PRAAx] succ (two * quo (succ (succ k)) two) ≐ succ (succ k) :=
                      (succ_eq_add_one _).eqTrans ((congrAdd (.eqRefl _) hrem2.wk).eqSymm.eqTrans hdm.eqSymm)
                    exact (mul_comm _ two).eqTrans
                      ((pred_succ _).eqSymm.eqTrans ((congrPred hadd).eqTrans (pred_succ _)))
                  have hcop_q2 : (lt one q' :: Δ'') ⊢[PRAAx] gcd q' two ≐ one :=
                    Gcd.coprime_symm (coprime_two_of_odd hodd'.wk.wk.wk.wk)
                  have hdvd_q_half : (lt one q' :: Δ'') ⊢[PRAAx] dvd q' (quo (succ (succ k)) two) :=
                    Gcd.gauss hcop_q2 (dvd_congr (hdvd_2.eqSymm.eqTrans (mul_comm _ two)) hdvd_q)
                  have hhalf_eq : (lt one q' :: Δ'') ⊢[PRAAx]
                      quo (succ (succ k)) two ≐ q' * quo (quo (succ (succ k)) two) q' :=
                    factor_of_dvd hdvd_q_half
                  have hfull : (lt one q' :: Δ'') ⊢[PRAAx]
                      succ (succ k) ≐ (two * q') * quo (quo (succ (succ k)) two) q' + one := by
                    have hsk : (lt one q' :: Δ'') ⊢[PRAAx]
                        succ k ≐ (two * q') * quo (quo (succ (succ k)) two) q' :=
                      hdvd_2.eqSymm.eqTrans
                        ((mul_comm _ two).eqTrans
                          ((congrMul (.eqRefl two) hhalf_eq).eqTrans (mul_assoc two q' _).eqSymm))
                    exact (succ_eq_add_one (succ k)).eqTrans (congrAdd hsk (.eqRefl one))
                  exact (div_mod_unique_at hpos_2q hfull h2_le_2q).andE₂.eqTrans
                    (rem_one_of_two_le_sb h2_le_2q).eqSymm
                · have hq1 : (le q' one :: Δ'') ⊢[PRAAx] q' ≐ one :=
                    le_antisymm Prf.hyp0 hq'.wk.wk.wk.wk
                  have h2q_eq : (le q' one :: Δ'') ⊢[PRAAx] two * q' ≐ two :=
                    (congrMul (.eqRefl two) hq1).eqTrans (Common.mul_one_right two)
                  exact (congrAp2 remF (.eqRefl _) h2q_eq).eqTrans
                    (hrem2.wk.eqTrans
                      ((rem_one_of_two_le_sb (le_refl two)).eqSymm.eqTrans
                        (congrAp2 remF (.eqRefl one) h2q_eq.eqSymm)))
              have hR0 : Δ'' ⊢[PRAAx]
                  monus one (isP (succ (succ k)) * eqb (rem (succ (succ k)) (two * q')) (rem one (two * q'))) ≐ zero :=
                (congrMonus (.eqRefl one) ((congrMul Prf.hyp1 (eqb_of_eq hrem2q)).eqTrans (one_mul one))).eqTrans
                  (monus_self one)
              have hL0 : Δ'' ⊢[PRAAx]
                  monus one (isP (succ (succ k)) * eqb (rem (succ (succ k)) q') (rem one q')) ≐ zero :=
                (congrMonus (.eqRefl one) ((congrMul Prf.hyp1 Prf.hyp0).eqTrans (one_mul one))).eqTrans
                  (monus_self one)
              exact le_congr
                (Common.congrEqb hL0 (.eqRefl zero)).eqSymm
                (Common.congrEqb hR0 (.eqRefl zero)).eqSymm
                (le_refl _)
        have hfac : Δ' ⊢[PRAAx]
            le (inst2 (WeightedSelection.factor natEulerTable modOnePrimeSelector) k q')
               (inst2 (WeightedSelection.factor natEulerTable modOnePrimeSelector) k (two * q')) :=
          le_congr
            (factor_natEuler_at_sb modOnePrimeSelector k q').eqSymm
            (factor_natEuler_at_sb modOnePrimeSelector k (two * q')).eqSymm
            (add_le_add_left (succ k) hsel_le)
        exact le_congr (prod_succ' _ k q').eqSymm
          ((mul_assoc two _ _).eqTrans (congrMul (.eqRefl two) (prod_succ' _ k (two * q')).eqSymm))
          (Common.mul_le_mul hih.wk hfac)
  exact himp.impE (.andI hq hodd)

/-- Parity-doubling transfer for `low_H`: lifts any `low_H` bound at odd `q ≥ 1`
to `2q` with constant multiplied by `2^{phi q}` (while `phi (2q) = phi q`). -/
theorem modOnePrime_low_H_double_odd {q L N A₁ : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hodd : Γ ⊢[PRAAx] par q ≐ one)
    (hlow : Γ ⊢[PRAAx]
      le (L * pw (ap2 (prodF (base natEulerTable)) N q) (phi q))
         (A₁ * pw (ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) N q) (phi q))) :
    Γ ⊢[PRAAx]
      le (L * pw (ap2 (prodF (base natEulerTable)) N (two * q)) (phi (two * q)))
         ((A₁ * pw two (phi q)) *
            pw (ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) N (two * q)) (phi (two * q))) := by
  have hden : Γ ⊢[PRAAx]
      ap2 (prodF (base natEulerTable)) N (two * q) ≐ ap2 (prodF (base natEulerTable)) N q :=
    prod_congr_bounded (base natEulerTable) (base natEulerTable) (two * q) q N
      (by
        ipra_enter [_hi]
        exact (base_natEulerTable_at (var 0) (Syn.shift (two * q))).eqTrans
          (base_natEulerTable_at (var 0) (Syn.shift q)).eqSymm)
  have hphi := phi_two_mul_odd hodd
  have hw_pow : Γ ⊢[PRAAx]
      le (pw (ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) N q) (phi q))
         (pw two (phi q) *
            pw (ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) N (two * q)) (phi q)) :=
    le_congr (.eqRefl _) (pw_mul_bases two _ (phi q))
      (pw_le_pw (phi q) (modOnePrime_weight_le_two_mul_double_odd N hq hodd))
  have hstep := le_trans hlow
    (le_congr (.eqRefl _) (mul_assoc A₁ (pw two (phi q)) _).eqSymm
      (mul_le_mul_left A₁ hw_pow))
  exact le_congr
    (congrMul (.eqRefl L) (Combinatorics.BinomialTheorem.congrPw hden hphi)).eqSymm
    (congrMul (.eqRefl (A₁ * pw two (phi q)))
      (Combinatorics.BinomialTheorem.congrPw (.eqRefl _) hphi)).eqSymm
    hstep

-- ============================================================================
-- Section 2: Unconditional quadratic-nonresidue window bounds (`q = 1, 2`)
-- ============================================================================

/-- Model-level unconditional single-window quadratic-nonresidue layer bound at `q = 1`. -/
theorem quadNonresidue_singleWindow_le_layers_one_in_model {D : PRAModel} {x : D.V}
    {X Y E₀ E₁ M d : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hd : prime d ∈ theory D x) (hodd : (par d ≐ one) ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x) (hE₀₁ : le E₀ E₁ ∈ theory D x)
    (h1M : le (pw two E₁) (succ M) ∈ theory D x) (hMY : le M Y ∈ theory D x)
    (hdoub : le (two * ((two * pw two (phi one)) * (two * pw two (phi one)) *
        modOneMertensConst one * modOneMertensConst one * E₀ * quadTwistMertensConst one d * E₀))
      E₁ ∈ theory D x) :
    le (pw two (monus (pw two (pred E₀)) one * E₀ * width X Y M))
       (ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d one))) ∈ theory D x := by
  have hE₁ : le two E₁ ∈ theory D x := by ipra_derive [hE₀, hE₀₁]; exact le_trans hE₀ hE₀₁
  have hlow : le (E₁ * pw (denominator natEulerTable (inst2 dyadicEulerSchedule zero E₁) one) (phi one))
      (two * pw (weight natEulerTable modOnePrimeSelector (inst2 dyadicEulerSchedule zero E₁) one) (phi one))
      ∈ theory D x := by
    ipra_derive [hE₁]
    have hfloor : [le two E₁] ⊢[PRAAx] le (pw two E₁) (two + inst2 dyadicEulerSchedule zero E₁) :=
      le_of_eq_sb ((two_add_dyadicEulerSchedule (k := zero) hE₁).eqTrans
        (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) (add_zero E₁))).eqSymm
    exact modOnePrime_low_H_one hE₁ hfloor
  exact quadTwist_singleWindow_le_layers (A₁ := two) hx hxy
    (of_derivation .nil (le_refl one)) hd hodd (of_derivation .nil (gcd_one_left_sb d))
    hE₀ hE₀₁ h1M hMY (of_derivation .nil one_le_two_sb) hdoub hlow
where
  le_of_eq_sb {m : ℕ} {Δ : List (Fm PTm m)} {a b : PTm m} (h : Δ ⊢[PRAAx] a ≐ b) :
      Δ ⊢[PRAAx] le a b :=
    le_congr (.eqRefl a) h (le_refl a)

/-- Pure embedded iPRA unconditional single-window quadratic-nonresidue layer bound at `q = 1`. -/
theorem quadNonresidue_singleWindow_le_layers_one {X Y E₀ E₁ M d : PTm n}
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y)
    (hd : Γ ⊢[PRAAx] prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hE₀ : Γ ⊢[PRAAx] le two E₀) (hE₀₁ : Γ ⊢[PRAAx] le E₀ E₁)
    (h1M : Γ ⊢[PRAAx] le (pw two E₁) (succ M)) (hMY : Γ ⊢[PRAAx] le M Y)
    (hdoub : Γ ⊢[PRAAx] le (two * ((two * pw two (phi one)) * (two * pw two (phi one)) *
        modOneMertensConst one * modOneMertensConst one * E₀ * quadTwistMertensConst one d * E₀))
      E₁) :
    Γ ⊢[PRAAx]
      le (pw two (monus (pw two (pred E₀)) one * E₀ * width X Y M))
         (ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d one))) := by
  let xX : PTm 1 := fstT (var 0)
  let xY : PTm 1 := fstT (sndT (var 0))
  let xE₀ : PTm 1 := fstT (sndT (sndT (var 0)))
  let xE₁ : PTm 1 := fstT (sndT (sndT (sndT (var 0))))
  let xM : PTm 1 := fstT (sndT (sndT (sndT (sndT (var 0)))))
  let xd : PTm 1 := sndT (sndT (sndT (sndT (sndT (var 0)))))
  let p : PTm n := pairT X (pairT Y (pairT E₀ (pairT E₁ (pairT M d))))
  let θ : Fm PTm 1 :=
    (le one xX ⋏ le xX xY ⋏ (isP xd ≐ one) ⋏ (par xd ≐ one) ⋏
      le two xE₀ ⋏ le xE₀ xE₁ ⋏ le (pw two xE₁) (succ xM) ⋏ le xM xY ⋏
      le (two * ((two * pw two (phi one)) * (two * pw two (phi one)) *
          modOneMertensConst one * modOneMertensConst one * xE₀ * quadTwistMertensConst one xd * xE₀))
        xE₁) ⟶
    le (pw two (monus (pw two (pred xE₀)) one * xE₀ * width xX xY xM))
       (ap2 (prodF (layer twistedPrimeBase)) (monus xY xX) (layerInput xX xY (pairT xd one)))
  have hclosed : ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all θ := by
    refine pra_of_models (.all (.qf (by unfold θ; repeat' constructor))) fun D x => ?_
    have hcases : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
    rw [hcases]
    change θ ∈ theory D x
    rw [GeneratedModels.mem_imp_iff]
    intro hprem
    rcases GeneratedModels.mem_and_iff.mp hprem with ⟨hx', hprem⟩
    rcases GeneratedModels.mem_and_iff.mp hprem with ⟨hxy', hprem⟩
    rcases GeneratedModels.mem_and_iff.mp hprem with ⟨hpd', hprem⟩
    rcases GeneratedModels.mem_and_iff.mp hprem with ⟨hodd', hprem⟩
    rcases GeneratedModels.mem_and_iff.mp hprem with ⟨hE₀', hprem⟩
    rcases GeneratedModels.mem_and_iff.mp hprem with ⟨hE₀₁', hprem⟩
    rcases GeneratedModels.mem_and_iff.mp hprem with ⟨h1M', hprem⟩
    rcases GeneratedModels.mem_and_iff.mp hprem with ⟨hMY', hdoub'⟩
    have hdp : prime xd ∈ theory D x := by ipra_derive [hpd']; exact prime_of_isP hpd'
    exact quadNonresidue_singleWindow_le_layers_one_in_model hx' hxy' hdp hodd' hE₀' hE₀₁' h1M' hMY' hdoub'
  have hinst : Γ ⊢[PRAAx] θ.subst ![p] :=
    inst (Γ := Γ) hclosed.allOpen ![p]
  have hx_eq : Γ ⊢[PRAAx] Syn.subst ![p] xX ≐ X := by
    simp only [xX, subst_fstT, Syn.subst_var, Matrix.cons_val_zero]; exact fst_pair _ _
  have hY_eq : Γ ⊢[PRAAx] Syn.subst ![p] xY ≐ Y := by
    simp only [xY, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
    exact (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hE₀_eq : Γ ⊢[PRAAx] Syn.subst ![p] xE₀ ≐ E₀ := by
    simp only [xE₀, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
    exact (congrFst ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (fst_pair _ _)
  have hE₁_eq : Γ ⊢[PRAAx] Syn.subst ![p] xE₁ ≐ E₁ := by
    simp only [xE₁, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
    exact (congrFst ((congrSnd ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans
      (snd_pair _ _))).eqTrans (fst_pair _ _)
  have hM_eq : Γ ⊢[PRAAx] Syn.subst ![p] xM ≐ M := by
    simp only [xM, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
    exact (congrFst ((congrSnd ((congrSnd ((congrSnd (snd_pair _ _)).eqTrans
      (snd_pair _ _))).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ _))).eqTrans (fst_pair _ _)
  have hd_eq : Γ ⊢[PRAAx] Syn.subst ![p] xd ≐ d := by
    simp only [xd, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
    exact (congrSnd ((congrSnd ((congrSnd ((congrSnd (snd_pair _ _)).eqTrans
      (snd_pair _ _))).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ _)
  dsimp only [θ] at hinst
  rw [Fm.subst_imp, Fm.subst_and, Fm.subst_and, Fm.subst_and, Fm.subst_and,
    Fm.subst_and, Fm.subst_and, Fm.subst_and, Fm.subst_and,
    subst_isP_eq_one_sb] at hinst
  simp only [subst_le, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus, PTm.subst_pred,
    subst_modOneMertensConst_sb, subst_quadTwistMertensConst_sb,
    subst_pw_sb, subst_phi_sb, subst_prod_layer_sb, subst_par_sb, subst_width_sb,
    subst_layerInput_sb, subst_pairT, PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hinst
  change Γ ⊢[PRAAx]
    (le one (Syn.subst ![p] xX) ⋏ le (Syn.subst ![p] xX) (Syn.subst ![p] xY) ⋏
      (isP (Syn.subst ![p] xd) ≐ one) ⋏ (par (Syn.subst ![p] xd) ≐ one) ⋏
      le two (Syn.subst ![p] xE₀) ⋏ le (Syn.subst ![p] xE₀) (Syn.subst ![p] xE₁) ⋏
      le (pw two (Syn.subst ![p] xE₁)) (succ (Syn.subst ![p] xM)) ⋏
      le (Syn.subst ![p] xM) (Syn.subst ![p] xY) ⋏
      le (two * ((two * pw two (phi one)) * (two * pw two (phi one)) *
          modOneMertensConst one * modOneMertensConst one * Syn.subst ![p] xE₀ *
          quadTwistMertensConst one (Syn.subst ![p] xd) * Syn.subst ![p] xE₀))
        (Syn.subst ![p] xE₁)) ⟶
    le (pw two (monus (pw two (pred (Syn.subst ![p] xE₀))) one * Syn.subst ![p] xE₀ *
          width (Syn.subst ![p] xX) (Syn.subst ![p] xY) (Syn.subst ![p] xM)))
       (ap2 (prodF (layer twistedPrimeBase)) (monus (Syn.subst ![p] xY) (Syn.subst ![p] xX))
          (layerInput (Syn.subst ![p] xX) (Syn.subst ![p] xY) (pairT (Syn.subst ![p] xd) one))) at hinst
  have hpd_inst : Γ ⊢[PRAAx] isP (Syn.subst ![p] xd) ≐ one :=
    (Mobius.congrIsP hd_eq).eqTrans (isP_of_prime hd)
  have hdoub_inst : Γ ⊢[PRAAx]
      le (two * ((two * pw two (phi one)) * (two * pw two (phi one)) *
          modOneMertensConst one * modOneMertensConst one * Syn.subst ![p] xE₀ *
          quadTwistMertensConst one (Syn.subst ![p] xd) * Syn.subst ![p] xE₀))
        (Syn.subst ![p] xE₁) := by
    have hconst := congr_quadTwistMertensConst_sb (q := one) hd_eq
    exact le_congr
      (congrMul (.eqRefl two)
        (congrMul (congrMul (congrMul (.eqRefl _) hE₀_eq.eqSymm) hconst.eqSymm) hE₀_eq.eqSymm))
      hE₁_eq.eqSymm hdoub
  have hres := hinst.impE
    (.andI (le_congr (.eqRefl one) hx_eq.eqSymm hx)
      (.andI (le_congr hx_eq.eqSymm hY_eq.eqSymm hxy)
        (.andI hpd_inst
          (.andI ((congrAp1 parF hd_eq).eqTrans hodd)
            (.andI (le_congr (.eqRefl two) hE₀_eq.eqSymm hE₀)
              (.andI (le_congr hE₀_eq.eqSymm hE₁_eq.eqSymm hE₀₁)
                (.andI (le_congr (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) hE₁_eq.eqSymm)
                    (congrSucc hM_eq.eqSymm) h1M)
                  (.andI (le_congr hM_eq.eqSymm hY_eq.eqSymm hMY) hdoub_inst))))))))
  have hL_eq : Γ ⊢[PRAAx]
      pw two (monus (pw two (pred (Syn.subst ![p] xE₀))) one * Syn.subst ![p] xE₀ *
        width (Syn.subst ![p] xX) (Syn.subst ![p] xY) (Syn.subst ![p] xM)) ≐
      pw two (monus (pw two (pred E₀)) one * E₀ * width X Y M) :=
    Combinatorics.BinomialTheorem.congrPw (.eqRefl two)
      (congrMul (congrMul (congrMonus (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) (congrPred hE₀_eq)) (.eqRefl one)) hE₀_eq)
        (by
          unfold width RangeMaximum.maxT
          exact congrMonus (congrAp2 quoF (congrMul hx_eq hY_eq)
            (congrAdd hx_eq (congrMonus hM_eq hx_eq))) hx_eq))
  have hR_eq : Γ ⊢[PRAAx]
      ap2 (prodF (layer twistedPrimeBase)) (monus (Syn.subst ![p] xY) (Syn.subst ![p] xX))
        (layerInput (Syn.subst ![p] xX) (Syn.subst ![p] xY) (pairT (Syn.subst ![p] xd) one)) ≐
      ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d one)) :=
    congrAp2 (prodF (layer twistedPrimeBase)) (congrMonus hY_eq hx_eq)
      (congrPairT (congrPairT hx_eq hY_eq) (congrPairT hd_eq (.eqRefl one)))
  exact le_congr hL_eq hR_eq hres

/-- Model-level unconditional single-window quadratic-nonresidue layer bound at `q = 2`. -/
theorem quadNonresidue_singleWindow_le_layers_two_in_model {D : PRAModel} {x : D.V}
    {X Y E₀ E₁ M d : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hd : prime d ∈ theory D x) (hodd : (par d ≐ one) ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x) (hE₀₁ : le E₀ E₁ ∈ theory D x)
    (h1M : le (pw two E₁) (succ M) ∈ theory D x) (hMY : le M Y ∈ theory D x)
    (hdoub : le (two * ((num 4 * pw two (phi two)) * (num 4 * pw two (phi two)) *
        modOneMertensConst two * modOneMertensConst two * E₀ * quadTwistMertensConst two d * E₀))
      E₁ ∈ theory D x) :
    le (pw two (monus (pw two (pred E₀)) one * E₀ * width X Y M))
       (ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d two))) ∈ theory D x := by
  have hE₁ : le two E₁ ∈ theory D x := by ipra_derive [hE₀, hE₀₁]; exact le_trans hE₀ hE₀₁
  have hcop : (gcd two d ≐ one) ∈ theory D x := by ipra_derive [hodd]; exact coprime_two_of_odd hodd
  have hlow : le (E₁ * pw (denominator natEulerTable (inst2 dyadicEulerSchedule zero E₁) two) (phi two))
      (num 4 * pw (weight natEulerTable modOnePrimeSelector (inst2 dyadicEulerSchedule zero E₁) two) (phi two))
      ∈ theory D x := by
    ipra_derive [hE₁]
    have hfloor : [le two E₁] ⊢[PRAAx] le (pw two E₁) (two + inst2 dyadicEulerSchedule zero E₁) :=
      le_congr (.eqRefl _)
        ((two_add_dyadicEulerSchedule (k := zero) hE₁).eqTrans
          (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) (add_zero E₁))).eqSymm
        (le_refl _)
    exact modOnePrime_low_H_two hE₁ hfloor
  exact quadTwist_singleWindow_le_layers (A₁ := num 4) hx hxy
    (of_derivation .nil one_le_two_sb) hd hodd hcop
    hE₀ hE₀₁ h1M hMY (of_derivation .nil (by ipra_le!)) hdoub hlow

/-- Pure embedded iPRA unconditional single-window quadratic-nonresidue layer bound at `q = 2`. -/
theorem quadNonresidue_singleWindow_le_layers_two {X Y E₀ E₁ M d : PTm n}
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y)
    (hd : Γ ⊢[PRAAx] prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hE₀ : Γ ⊢[PRAAx] le two E₀) (hE₀₁ : Γ ⊢[PRAAx] le E₀ E₁)
    (h1M : Γ ⊢[PRAAx] le (pw two E₁) (succ M)) (hMY : Γ ⊢[PRAAx] le M Y)
    (hdoub : Γ ⊢[PRAAx] le (two * ((num 4 * pw two (phi two)) * (num 4 * pw two (phi two)) *
        modOneMertensConst two * modOneMertensConst two * E₀ * quadTwistMertensConst two d * E₀))
      E₁) :
    Γ ⊢[PRAAx]
      le (pw two (monus (pw two (pred E₀)) one * E₀ * width X Y M))
         (ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d two))) := by
  let xX : PTm 1 := fstT (var 0)
  let xY : PTm 1 := fstT (sndT (var 0))
  let xE₀ : PTm 1 := fstT (sndT (sndT (var 0)))
  let xE₁ : PTm 1 := fstT (sndT (sndT (sndT (var 0))))
  let xM : PTm 1 := fstT (sndT (sndT (sndT (sndT (var 0)))))
  let xd : PTm 1 := sndT (sndT (sndT (sndT (sndT (var 0)))))
  let p : PTm n := pairT X (pairT Y (pairT E₀ (pairT E₁ (pairT M d))))
  let θ : Fm PTm 1 :=
    (le one xX ⋏ le xX xY ⋏ (isP xd ≐ one) ⋏ (par xd ≐ one) ⋏
      le two xE₀ ⋏ le xE₀ xE₁ ⋏ le (pw two xE₁) (succ xM) ⋏ le xM xY ⋏
      le (two * ((num 4 * pw two (phi two)) * (num 4 * pw two (phi two)) *
          modOneMertensConst two * modOneMertensConst two * xE₀ * quadTwistMertensConst two xd * xE₀))
        xE₁) ⟶
    le (pw two (monus (pw two (pred xE₀)) one * xE₀ * width xX xY xM))
       (ap2 (prodF (layer twistedPrimeBase)) (monus xY xX) (layerInput xX xY (pairT xd two)))
  have hclosed : ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all θ := by
    refine pra_of_models (.all (.qf (by unfold θ; repeat' constructor))) fun D x => ?_
    have hcases : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
    rw [hcases]
    change θ ∈ theory D x
    rw [GeneratedModels.mem_imp_iff]
    intro hprem
    rcases GeneratedModels.mem_and_iff.mp hprem with ⟨hx', hprem⟩
    rcases GeneratedModels.mem_and_iff.mp hprem with ⟨hxy', hprem⟩
    rcases GeneratedModels.mem_and_iff.mp hprem with ⟨hpd', hprem⟩
    rcases GeneratedModels.mem_and_iff.mp hprem with ⟨hodd', hprem⟩
    rcases GeneratedModels.mem_and_iff.mp hprem with ⟨hE₀', hprem⟩
    rcases GeneratedModels.mem_and_iff.mp hprem with ⟨hE₀₁', hprem⟩
    rcases GeneratedModels.mem_and_iff.mp hprem with ⟨h1M', hprem⟩
    rcases GeneratedModels.mem_and_iff.mp hprem with ⟨hMY', hdoub'⟩
    have hdp : prime xd ∈ theory D x := by ipra_derive [hpd']; exact prime_of_isP hpd'
    exact quadNonresidue_singleWindow_le_layers_two_in_model hx' hxy' hdp hodd' hE₀' hE₀₁' h1M' hMY' hdoub'
  have hinst : Γ ⊢[PRAAx] θ.subst ![p] :=
    inst (Γ := Γ) hclosed.allOpen ![p]
  have hx_eq : Γ ⊢[PRAAx] Syn.subst ![p] xX ≐ X := by
    simp only [xX, subst_fstT, Syn.subst_var, Matrix.cons_val_zero]; exact fst_pair _ _
  have hY_eq : Γ ⊢[PRAAx] Syn.subst ![p] xY ≐ Y := by
    simp only [xY, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
    exact (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hE₀_eq : Γ ⊢[PRAAx] Syn.subst ![p] xE₀ ≐ E₀ := by
    simp only [xE₀, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
    exact (congrFst ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (fst_pair _ _)
  have hE₁_eq : Γ ⊢[PRAAx] Syn.subst ![p] xE₁ ≐ E₁ := by
    simp only [xE₁, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
    exact (congrFst ((congrSnd ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans
      (snd_pair _ _))).eqTrans (fst_pair _ _)
  have hM_eq : Γ ⊢[PRAAx] Syn.subst ![p] xM ≐ M := by
    simp only [xM, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
    exact (congrFst ((congrSnd ((congrSnd ((congrSnd (snd_pair _ _)).eqTrans
      (snd_pair _ _))).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ _))).eqTrans (fst_pair _ _)
  have hd_eq : Γ ⊢[PRAAx] Syn.subst ![p] xd ≐ d := by
    simp only [xd, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
    exact (congrSnd ((congrSnd ((congrSnd ((congrSnd (snd_pair _ _)).eqTrans
      (snd_pair _ _))).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ _)
  dsimp only [θ] at hinst
  rw [Fm.subst_imp, Fm.subst_and, Fm.subst_and, Fm.subst_and, Fm.subst_and,
    Fm.subst_and, Fm.subst_and, Fm.subst_and, Fm.subst_and,
    subst_isP_eq_one_sb] at hinst
  simp only [subst_le, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus, PTm.subst_pred,
    subst_modOneMertensConst_sb, subst_quadTwistMertensConst_sb, subst_four_sb,
    subst_pw_sb, subst_phi_sb, subst_prod_layer_sb, subst_par_sb, subst_width_sb,
    subst_layerInput_sb, subst_pairT, PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hinst
  change Γ ⊢[PRAAx]
    (le one (Syn.subst ![p] xX) ⋏ le (Syn.subst ![p] xX) (Syn.subst ![p] xY) ⋏
      (isP (Syn.subst ![p] xd) ≐ one) ⋏ (par (Syn.subst ![p] xd) ≐ one) ⋏
      le two (Syn.subst ![p] xE₀) ⋏ le (Syn.subst ![p] xE₀) (Syn.subst ![p] xE₁) ⋏
      le (pw two (Syn.subst ![p] xE₁)) (succ (Syn.subst ![p] xM)) ⋏
      le (Syn.subst ![p] xM) (Syn.subst ![p] xY) ⋏
      le (two * ((num 4 * pw two (phi two)) * (num 4 * pw two (phi two)) *
          modOneMertensConst two * modOneMertensConst two * Syn.subst ![p] xE₀ *
          quadTwistMertensConst two (Syn.subst ![p] xd) * Syn.subst ![p] xE₀))
        (Syn.subst ![p] xE₁)) ⟶
    le (pw two (monus (pw two (pred (Syn.subst ![p] xE₀))) one * Syn.subst ![p] xE₀ *
          width (Syn.subst ![p] xX) (Syn.subst ![p] xY) (Syn.subst ![p] xM)))
       (ap2 (prodF (layer twistedPrimeBase)) (monus (Syn.subst ![p] xY) (Syn.subst ![p] xX))
          (layerInput (Syn.subst ![p] xX) (Syn.subst ![p] xY) (pairT (Syn.subst ![p] xd) two))) at hinst
  have hpd_inst : Γ ⊢[PRAAx] isP (Syn.subst ![p] xd) ≐ one :=
    (Mobius.congrIsP hd_eq).eqTrans (isP_of_prime hd)
  have hdoub_inst : Γ ⊢[PRAAx]
      le (two * ((num 4 * pw two (phi two)) * (num 4 * pw two (phi two)) *
          modOneMertensConst two * modOneMertensConst two * Syn.subst ![p] xE₀ *
          quadTwistMertensConst two (Syn.subst ![p] xd) * Syn.subst ![p] xE₀))
        (Syn.subst ![p] xE₁) := by
    have hconst := congr_quadTwistMertensConst_sb (q := two) hd_eq
    exact le_congr
      (congrMul (.eqRefl two)
        (congrMul (congrMul (congrMul (.eqRefl _) hE₀_eq.eqSymm) hconst.eqSymm) hE₀_eq.eqSymm))
      hE₁_eq.eqSymm hdoub
  have hres := hinst.impE
    (.andI (le_congr (.eqRefl one) hx_eq.eqSymm hx)
      (.andI (le_congr hx_eq.eqSymm hY_eq.eqSymm hxy)
        (.andI hpd_inst
          (.andI ((congrAp1 parF hd_eq).eqTrans hodd)
            (.andI (le_congr (.eqRefl two) hE₀_eq.eqSymm hE₀)
              (.andI (le_congr hE₀_eq.eqSymm hE₁_eq.eqSymm hE₀₁)
                (.andI (le_congr (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) hE₁_eq.eqSymm)
                    (congrSucc hM_eq.eqSymm) h1M)
                  (.andI (le_congr hM_eq.eqSymm hY_eq.eqSymm hMY) hdoub_inst))))))))
  have hL_eq : Γ ⊢[PRAAx]
      pw two (monus (pw two (pred (Syn.subst ![p] xE₀))) one * Syn.subst ![p] xE₀ *
        width (Syn.subst ![p] xX) (Syn.subst ![p] xY) (Syn.subst ![p] xM)) ≐
      pw two (monus (pw two (pred E₀)) one * E₀ * width X Y M) :=
    Combinatorics.BinomialTheorem.congrPw (.eqRefl two)
      (congrMul (congrMul (congrMonus (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) (congrPred hE₀_eq)) (.eqRefl one)) hE₀_eq)
        (by
          unfold width RangeMaximum.maxT
          exact congrMonus (congrAp2 quoF (congrMul hx_eq hY_eq)
            (congrAdd hx_eq (congrMonus hM_eq hx_eq))) hx_eq))
  have hR_eq : Γ ⊢[PRAAx]
      ap2 (prodF (layer twistedPrimeBase)) (monus (Syn.subst ![p] xY) (Syn.subst ![p] xX))
        (layerInput (Syn.subst ![p] xX) (Syn.subst ![p] xY) (pairT (Syn.subst ![p] xd) two)) ≐
      ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d two)) :=
    congrAp2 (prodF (layer twistedPrimeBase)) (congrMonus hY_eq hx_eq)
      (congrPairT (congrPairT hx_eq hY_eq) (congrPairT hd_eq (.eqRefl two)))
  exact le_congr hL_eq hR_eq hres

-- ============================================================================
-- Section 3: Arbitrary-modulus `OrderProgram` & surface-volume bridges
-- ============================================================================

/-- Transport `MaximalOrderEulerLower.OrderProgram.euler_lower` onto `natEulerTable`
along any bounded-multiplicity row map `g_map`. -/
theorem orderProgram_euler_lower_natEuler {D : PRAModel} {x : D.V}
    (p : Analysis.RationalIntegralRepresentation.OrderProgram)
    (V Sel g_map : PTm 2) {L B N y mult : PTm 1}
    (ord : Analysis.RationalIntegralRepresentation.orderData p.E p.e p.d p.D ∈ theory D x)
    (keep :
      let qE := p.enlarged
      let b := Analysis.RationalIntegralRepresentation.ClassTable.lowerTable qE.E qE.e qE.d qE.D (pw two L)
      let I := b.orderedCount b.v one
      ∀ t, lt t I ∈ theory D x →
        le (two + B) ((b.orderedRows b.v).modulus t) ∈ theory D x →
        selected D x V t (var 0))
    (fit :
      let qE := p.enlarged
      let b := Analysis.RationalIntegralRepresentation.ClassTable.lowerTable qE.E qE.e qE.d qE.D (pw two L)
      let I := b.orderedCount b.v one
      ∀ i, lt i I ∈ theory D x → le (inst2 g_map i (var 0)) N ∈ theory D x)
    (rows :
      let qE := p.enlarged
      let b := Analysis.RationalIntegralRepresentation.ClassTable.lowerTable qE.E qE.e qE.d qE.D (pw two L)
      let g_ord := (b.orderedRows b.v).degreeTail
      let I := b.orderedCount b.v one
      ∀ i, lt i I ∈ theory D x → selected D x V i (var 0) →
        lt (inst2 g_map i (var 0)) N ∈ theory D x ∧
        selected D x Sel (inst2 g_map i (var 0)) y ∧
        (inst2 g_ord i (var 0) ≐ inst2 natEulerTable (inst2 g_map i (var 0)) y) ∈ theory D x)
    (cap :
      let qE := p.enlarged
      let b := Analysis.RationalIntegralRepresentation.ClassTable.lowerTable qE.E qE.e qE.d qE.D (pw two L)
      let I := b.orderedCount b.v one
      ∀ j, lt j N ∈ theory D x → selected D x Sel j y →
        le (count g_map I (var 0) j) mult ∈ theory D x) :
    le (L * pw (denominator natEulerTable N y) mult)
       (Analysis.RationalIntegralRepresentation.ClassTable.lowerCoefficient p.enlarged.e p.enlarged.d p.enlarged.D B *
          pw (weight natEulerTable Sel N y) mult) ∈ theory D x := by
  let qE := p.enlarged
  let b := Analysis.RationalIntegralRepresentation.ClassTable.lowerTable qE.E qE.e qE.d qE.D (pw two L)
  let g_ord := (b.orderedRows b.v).degreeTail
  let I := b.orderedCount b.v one
  let A := Analysis.RationalIntegralRepresentation.ClassTable.lowerCoefficient qE.e qE.d qE.D B
  let Sel_y : PTm 2 := Syn.subst ![var 0, Syn.shift y] Sel
  have hSel_y_gen : ∀ {m : ℕ} (a b : PTm m),
      Syn.subst ![a, b] Sel_y = Syn.subst ![a, Syn.subst ![b] y] Sel := fun a b => by
    unfold Sel_y
    rw [Syn.subst_subst]
    congr 1; funext j; fin_cases j
    · rfl
    · change Syn.subst ![a, b] (Syn.shift y) = Syn.subst ![b] y
      unfold Syn.shift
      rw [Syn.subst_subst]
      exact congrArg (Syn.subst · y) (by funext i; fin_cases i; rfl)
  have hSel_y : ∀ i : PTm 1, inst2 Sel_y i (var 0) = inst2 Sel i y := fun i => by
    unfold inst2
    rw [hSel_y_gen i (var 0)]
    have hy : Syn.subst ![var 0] y = y := by
      have : (![var 0] : Fin 1 → PTm 1) = var := by funext j; fin_cases j; rfl
      rw [this, Syn.subst_id]
    rw [hy]
  have hsel_iff : ∀ i : PTm 1, selected D x Sel_y i (var 0) ↔ selected D x Sel i y := fun i => by
    unfold selected; rw [hSel_y]
  have hbase_eq : ∀ (k : PTm 1),
      (denominator natEulerTable k (var 0) ≐ denominator natEulerTable k y) ∈ theory D x :=
    fun k => of_derivation .nil (denominator_natEulerTable_congr k (var 0) y)
  have hw_eq : ∀ (k : PTm 1),
      (weight natEulerTable Sel_y k (var 0) ≐ weight natEulerTable Sel k y) ∈ theory D x := fun k =>
    of_derivation .nil (prod_congr_bounded _ _ (var 0) y k (by
      ipra_enter [_hi]
      simp only [WeightedSelection.factor, inst2, PTm.subst_add, subst_eqb, ConciseIPRA.PTm.subst_zero]
      have hb1 : [lt (var 0) (Syn.shift k)] ⊢[PRAAx]
          Syn.subst ![var 0, (var 1 : PTm 2)] (base natEulerTable) ≐ succ (var 0) :=
        base_natEulerTable_at (var 0) (var 1)
      have hb2 : [lt (var 0) (Syn.shift k)] ⊢[PRAAx]
          Syn.subst ![var 0, Syn.shift y] (base natEulerTable) ≐ succ (var 0) :=
        base_natEulerTable_at (var 0) (Syn.shift y)
      have hs : Syn.subst ![var 0, (var 1 : PTm 2)] Sel_y =
          Syn.subst ![var 0, Syn.shift y] Sel := by
        rw [hSel_y_gen (var 0) (var 1)]
        congr 1; funext j; fin_cases j
        · rfl
        · change Syn.subst ![var 1] y = Syn.shift y
          unfold Syn.shift
          exact congrArg (Syn.subst · y) (by funext i; fin_cases i; rfl)
      rw [hs]
      exact congrAdd (hb1.eqTrans hb2.eqSymm) (.eqRefl _)))
  have lo := p.euler_lower (L := L) (B := B) (V := V) ord keep
  have map := WeightedSelection.weight_power_le (M := D) (x := x)
    (V := g_ord) (W := V) (U := natEulerTable) (S := restrictTo N Sel_y)
    (g := g_map) (I := I) (N := succ N) (d := mult) (z := var 0) (y := var 0)
    (fun i hi => by
      have hf := fit i hi
      ipra_derive [hf]
      exact Order.lt_succ_of_le hf)
    (fun i hi hit => by
      obtain ⟨hj, hsel, heq⟩ := rows i hi hit
      refine ⟨restrict_iff.mpr ⟨hj, (hsel_iff _).mpr hsel⟩, ?_⟩
      have hb_eq : (inst2 natEulerTable (inst2 g_map i (var 0)) y ≐
          inst2 natEulerTable (inst2 g_map i (var 0)) (var 0)) ∈ theory D x :=
        of_derivation .nil (by
          simp only [natEulerTable, inst2, Syn.subst_var, Matrix.cons_val_zero]
          exact .eqRefl _)
      ipra_derive [heq, hb_eq]
      exact heq.eqTrans hb_eq)
    (fun j _ hit => by
      obtain ⟨hj, hsel⟩ := restrict_iff.mp hit
      exact cap j hj ((hsel_iff j).mp hsel))
  have cut : le N (succ N) ∈ theory D x := of_derivation .nil (le_succ_self N)
  have weq := weight_restrict natEulerTable Sel_y cut
  have pos_ord := WeightedSelection.positive (D := D) (x := x) g_ord I (var 0)
  have pos_nat := WeightedSelection.positive (D := D) (x := x) natEulerTable (succ N) (var 0)
  have hdn := hbase_eq N
  have hwn := hw_eq N
  ipra_derive [lo, map, weq, pos_ord, pos_nat, hdn, hwn]
  have hpow : _ ⊢[PRAAx]
      pw (denominator natEulerTable N (var 0)) mult * pw (weight natEulerTable (restrictTo N Sel_y) (succ N) (var 0)) mult ≐
      pw (denominator natEulerTable (succ N) (var 0)) mult * pw (weight natEulerTable Sel_y N (var 0)) mult :=
    (pw_mul_bases _ _ mult).eqSymm.eqTrans
      ((Combinatorics.BinomialTheorem.congrPw
        ((mul_comm _ _).eqTrans (weq.eqTrans (mul_comm _ _))) (.eqRefl mult)).eqTrans
        (pw_mul_bases _ _ mult))
  have h1 := Common.mul_cancel_le pos_ord
    (le_trans
      (le_congr
        (by ipra_ring : _ ⊢[PRAAx]
          (L * denominator g_ord I (var 0)) * pw (denominator natEulerTable (succ N) (var 0)) mult ≐
          denominator g_ord I (var 0) * (L * pw (denominator natEulerTable (succ N) (var 0)) mult))
        (by ipra_ring : _ ⊢[PRAAx]
          (A * weight g_ord V I (var 0)) * pw (denominator natEulerTable (succ N) (var 0)) mult ≐
          A * (weight g_ord V I (var 0) * pw (denominator natEulerTable (succ N) (var 0)) mult))
        (mul_le_mul_right (pw (denominator natEulerTable (succ N) (var 0)) mult) lo))
      (le_congr (.eqRefl _)
        (by ipra_ring : _ ⊢[PRAAx]
          A * (denominator g_ord I (var 0) * pw (weight natEulerTable (restrictTo N Sel_y) (succ N) (var 0)) mult) ≐
          denominator g_ord I (var 0) * (A * pw (weight natEulerTable (restrictTo N Sel_y) (succ N) (var 0)) mult))
        (mul_le_mul_left A map)))
  have hfinal := Common.mul_cancel_le (pw_one_le pos_nat mult)
    (le_congr
      (by ipra_ring : _ ⊢[PRAAx]
        pw (denominator natEulerTable N (var 0)) mult * (L * pw (denominator natEulerTable (succ N) (var 0)) mult) ≐
        pw (denominator natEulerTable (succ N) (var 0)) mult * (L * pw (denominator natEulerTable N (var 0)) mult))
      ((by ipra_ring : _ ⊢[PRAAx]
          pw (denominator natEulerTable N (var 0)) mult * (A * pw (weight natEulerTable (restrictTo N Sel_y) (succ N) (var 0)) mult) ≐
          A * (pw (denominator natEulerTable N (var 0)) mult * pw (weight natEulerTable (restrictTo N Sel_y) (succ N) (var 0)) mult)).eqTrans
        ((congrMul (.eqRefl A) hpow).eqTrans
          (by ipra_ring : _ ⊢[PRAAx]
            A * (pw (denominator natEulerTable (succ N) (var 0)) mult * pw (weight natEulerTable Sel_y N (var 0)) mult) ≐
            pw (denominator natEulerTable (succ N) (var 0)) mult * (A * pw (weight natEulerTable Sel_y N (var 0)) mult))))
      (mul_le_mul_left (pw (denominator natEulerTable N (var 0)) mult) h1))
  exact le_congr
    (congrMul (.eqRefl L) (Combinatorics.BinomialTheorem.congrPw hdn (.eqRefl mult)))
    (congrMul (.eqRefl A) (Combinatorics.BinomialTheorem.congrPw hwn (.eqRefl mult)))
    hfinal

/-- Single-window quadratic-twist layer bound driven solely by one `OrderProgram`
lower-bound witness for `modOnePrimeSelector` at `N₁ = 2^{E₁} ∸ 2`. -/
theorem quadTwist_singleWindow_of_orderProgram {D : PRAModel} {x : D.V}
    (p : Analysis.RationalIntegralRepresentation.OrderProgram)
    (V g_map : PTm 2) {X Y E₀ E₁ M q d B : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hq : le one q ∈ theory D x) (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x) (hcop : (gcd q d ≐ one) ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x) (hE₀₁ : le E₀ E₁ ∈ theory D x)
    (h1M : le (pw two E₁) (succ M) ∈ theory D x) (hMY : le M Y ∈ theory D x)
    (hdoub : le (two * ((succ (Analysis.RationalIntegralRepresentation.ClassTable.lowerCoefficient p.enlarged.e p.enlarged.d p.enlarged.D B) * pw two (phi q)) *
        (succ (Analysis.RationalIntegralRepresentation.ClassTable.lowerCoefficient p.enlarged.e p.enlarged.d p.enlarged.D B) * pw two (phi q)) *
        modOneMertensConst q * modOneMertensConst q * E₀ * quadTwistMertensConst q d * E₀))
      E₁ ∈ theory D x)
    (ord : Analysis.RationalIntegralRepresentation.orderData p.E p.e p.d p.D ∈ theory D x)
    (keep :
      let qE := p.enlarged
      let b := Analysis.RationalIntegralRepresentation.ClassTable.lowerTable qE.E qE.e qE.d qE.D (pw two E₁)
      let I := b.orderedCount b.v one
      ∀ t, lt t I ∈ theory D x →
        le (two + B) ((b.orderedRows b.v).modulus t) ∈ theory D x →
        selected D x V t (var 0))
    (fit :
      let qE := p.enlarged
      let b := Analysis.RationalIntegralRepresentation.ClassTable.lowerTable qE.E qE.e qE.d qE.D (pw two E₁)
      let I := b.orderedCount b.v one
      ∀ i, lt i I ∈ theory D x →
        le (inst2 g_map i (var 0)) (inst2 dyadicEulerSchedule zero E₁) ∈ theory D x)
    (rows :
      let qE := p.enlarged
      let b := Analysis.RationalIntegralRepresentation.ClassTable.lowerTable qE.E qE.e qE.d qE.D (pw two E₁)
      let g_ord := (b.orderedRows b.v).degreeTail
      let I := b.orderedCount b.v one
      ∀ i, lt i I ∈ theory D x → selected D x V i (var 0) →
        lt (inst2 g_map i (var 0)) (inst2 dyadicEulerSchedule zero E₁) ∈ theory D x ∧
        selected D x modOnePrimeSelector (inst2 g_map i (var 0)) q ∧
        (inst2 g_ord i (var 0) ≐ inst2 natEulerTable (inst2 g_map i (var 0)) q) ∈ theory D x)
    (cap :
      let qE := p.enlarged
      let b := Analysis.RationalIntegralRepresentation.ClassTable.lowerTable qE.E qE.e qE.d qE.D (pw two E₁)
      let I := b.orderedCount b.v one
      ∀ j, lt j (inst2 dyadicEulerSchedule zero E₁) ∈ theory D x →
        selected D x modOnePrimeSelector j q →
        le (count g_map I (var 0) j) (phi q) ∈ theory D x) :
    le (pw two (monus (pw two (pred E₀)) one * E₀ * width X Y M))
       (ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d q))) ∈ theory D x := by
  let A₀ := Analysis.RationalIntegralRepresentation.ClassTable.lowerCoefficient p.enlarged.e p.enlarged.d p.enlarged.D B
  have hlow0 := orderProgram_euler_lower_natEuler p V modOnePrimeSelector g_map
    (L := E₁) (B := B) (N := inst2 dyadicEulerSchedule zero E₁) (y := q) (mult := phi q)
    ord keep fit rows cap
  have hlow : le (E₁ * pw (denominator natEulerTable (inst2 dyadicEulerSchedule zero E₁) q) (phi q))
      (succ A₀ * pw (weight natEulerTable modOnePrimeSelector (inst2 dyadicEulerSchedule zero E₁) q) (phi q))
      ∈ theory D x := by
    ipra_derive [hlow0]
    exact le_trans hlow0 (mul_le_mul_right _ (le_succ_self A₀))
  exact quadTwist_singleWindow_le_layers (A₁ := succ A₀) hx hxy hq hd hodd hcop
    hE₀ hE₀₁ h1M hMY (of_derivation .nil (Common.one_le_succ A₀)) hdoub hlow

/-- Geometric-shell quadratic-twist layer bound driven solely by two `OrderProgram`
lower-bound witnesses (`p_H` onto `modOnePrimeSelector`, `p_S` onto `quadSplitPrimeSelector`). -/
theorem quadTwist_geomShell_of_orderPrograms {D : PRAModel} {x : D.V}
    (p_H p_S : Analysis.RationalIntegralRepresentation.OrderProgram)
    (V_H g_H V_S g_S : PTm 2) {X Y E₀ S q d B_H B_S : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hq : le one q ∈ theory D x) (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x) (hcop : (gcd q d ≐ one) ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (ord_H : Analysis.RationalIntegralRepresentation.orderData p_H.E p_H.e p_H.d p_H.D ∈ theory D x)
    (ord_S : Analysis.RationalIntegralRepresentation.orderData p_S.E p_S.e p_S.d p_S.D ∈ theory D x)
    (hSY :
      let A₀ := succ (Analysis.RationalIntegralRepresentation.ClassTable.lowerCoefficient p_S.enlarged.e p_S.enlarged.d p_S.enlarged.D B_S)
      let A₁ := succ (Analysis.RationalIntegralRepresentation.ClassTable.lowerCoefficient p_H.enlarged.e p_H.enlarged.d p_H.enlarged.D B_H) * pw two (phi q)
      let R := autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)
      le (pw two (E₀ * pw R S)) (succ Y) ∈ theory D x)
    (witness_H :
      let A₀ := succ (Analysis.RationalIntegralRepresentation.ClassTable.lowerCoefficient p_S.enlarged.e p_S.enlarged.d p_S.enlarged.D B_S)
      let A₁ := succ (Analysis.RationalIntegralRepresentation.ClassTable.lowerCoefficient p_H.enlarged.e p_H.enlarged.d p_H.enlarged.D B_H) * pw two (phi q)
      let R := autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)
      ∀ k, le k S ∈ theory D x →
        let L := E₀ * pw R k
        let N := inst2 geomEulerSchedule k (pairT E₀ R)
        let qE := p_H.enlarged
        let b := Analysis.RationalIntegralRepresentation.ClassTable.lowerTable qE.E qE.e qE.d qE.D (pw two L)
        let g_ord := (b.orderedRows b.v).degreeTail
        let I := b.orderedCount b.v one
        (∀ t, lt t I ∈ theory D x → le (two + B_H) ((b.orderedRows b.v).modulus t) ∈ theory D x →
          selected D x V_H t (var 0)) ∧
        (∀ i, lt i I ∈ theory D x → le (inst2 g_H i (var 0)) N ∈ theory D x) ∧
        (∀ i, lt i I ∈ theory D x → selected D x V_H i (var 0) →
          lt (inst2 g_H i (var 0)) N ∈ theory D x ∧
          selected D x modOnePrimeSelector (inst2 g_H i (var 0)) q ∧
          (inst2 g_ord i (var 0) ≐ inst2 natEulerTable (inst2 g_H i (var 0)) q) ∈ theory D x) ∧
        (∀ j, lt j N ∈ theory D x → selected D x modOnePrimeSelector j q →
          le (count g_H I (var 0) j) (phi q) ∈ theory D x))
    (witness_S :
      let A₀ := succ (Analysis.RationalIntegralRepresentation.ClassTable.lowerCoefficient p_S.enlarged.e p_S.enlarged.d p_S.enlarged.D B_S)
      let A₁ := succ (Analysis.RationalIntegralRepresentation.ClassTable.lowerCoefficient p_H.enlarged.e p_H.enlarged.d p_H.enlarged.D B_H) * pw two (phi q)
      let R := autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)
      ∀ k, le k S ∈ theory D x →
        let L := E₀ * pw R k
        let N := inst2 geomEulerSchedule k (pairT E₀ R)
        let qE := p_S.enlarged
        let b := Analysis.RationalIntegralRepresentation.ClassTable.lowerTable qE.E qE.e qE.d qE.D (pw two L)
        let g_ord := (b.orderedRows b.v).degreeTail
        let I := b.orderedCount b.v one
        (∀ t, lt t I ∈ theory D x → le (two + B_S) ((b.orderedRows b.v).modulus t) ∈ theory D x →
          selected D x V_S t (var 0)) ∧
        (∀ i, lt i I ∈ theory D x → le (inst2 g_S i (var 0)) N ∈ theory D x) ∧
        (∀ i, lt i I ∈ theory D x → selected D x V_S i (var 0) →
          lt (inst2 g_S i (var 0)) N ∈ theory D x ∧
          selected D x quadSplitPrimeSelector (inst2 g_S i (var 0)) (pairT d q) ∧
          (inst2 g_ord i (var 0) ≐ inst2 natEulerTable (inst2 g_S i (var 0)) (pairT d q)) ∈ theory D x) ∧
        (∀ j, lt j N ∈ theory D x → selected D x quadSplitPrimeSelector j (pairT d q) →
          le (count g_S I (var 0) j) (two * phi q) ∈ theory D x)) :
    let A₀ := succ (Analysis.RationalIntegralRepresentation.ClassTable.lowerCoefficient p_S.enlarged.e p_S.enlarged.d p_S.enlarged.D B_S)
    let A₁ := succ (Analysis.RationalIntegralRepresentation.ClassTable.lowerCoefficient p_H.enlarged.e p_H.enlarged.d p_H.enlarged.D B_H) * pw two (phi q)
    le (pw two (geomShellGainSum X Y E₀
          (autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)) S))
       (ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d q))) ∈ theory D x := by
  intro A₀ A₁
  let A₀_raw := Analysis.RationalIntegralRepresentation.ClassTable.lowerCoefficient p_S.enlarged.e p_S.enlarged.d p_S.enlarged.D B_S
  let A₁_raw := Analysis.RationalIntegralRepresentation.ClassTable.lowerCoefficient p_H.enlarged.e p_H.enlarged.d p_H.enlarged.D B_H
  have hA₀ : le one A₀ ∈ theory D x := of_derivation .nil (Common.one_le_succ A₀_raw)
  have hA₁ : le one A₁ ∈ theory D x := of_derivation .nil (by
    exact le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul (Common.one_le_succ A₁_raw) (pw_one_le one_le_two_sb (phi q))))
  refine quadTwist_geomShell_le_layers (A₀ := A₀) (A₁ := A₁) hx hxy hq hd hodd hcop hE₀ hA₀ hA₁ hSY ?_ ?_
  · intro k hk
    obtain ⟨keep, fit, rows, cap⟩ := witness_H k hk
    have hlow0 := orderProgram_euler_lower_natEuler p_H V_H modOnePrimeSelector g_H
      ord_H keep fit rows cap
    have hlow1 : le ((E₀ * pw (autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)) k) *
          pw (denominator natEulerTable (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)))) q) (phi q))
        (succ A₁_raw *
          pw (weight natEulerTable modOnePrimeSelector (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)))) q) (phi q))
        ∈ theory D x := by
      ipra_derive [hlow0]
      exact le_trans hlow0 (mul_le_mul_right _ (le_succ_self A₁_raw))
    ipra_derive [hd, hlow1]
    exact low_copModOne_of_low_modOne hd hlow1
  · intro k hk
    obtain ⟨keep, fit, rows, cap⟩ := witness_S k hk
    have hlow0 := orderProgram_euler_lower_natEuler p_S V_S quadSplitPrimeSelector g_S
      ord_S keep fit rows cap
    ipra_derive [hlow0]
    exact le_trans hlow0 (mul_le_mul_right _ (le_succ_self A₀_raw))

/-- Lower-only single-window quadratic-twist layer bound from a single `productTable`
surface-error volume bracket for `modOnePrimeSelector` at `N₁ = 2^{E₁} ∸ 2`. -/
theorem quadTwist_singleWindow_of_surface_close {D : PRAModel} {x : D.V}
    {h g W u b : PTm 2} {A F : PTm 3}
    {X Y E₀ E₁ M q d I J r E K Xc a B d_m P Q E_surf d_vol : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hq : le one q ∈ theory D x) (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x) (hcop : (gcd q d ≐ one) ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x) (hE₀₁ : le E₀ E₁ ∈ theory D x)
    (h1M : le (pw two E₁) (succ M) ∈ theory D x) (hMY : le M Y ∈ theory D x)
    (hP : le one P ∈ theory D x) (hQ : le one Q ∈ theory D x) (hd_vol : le one d_vol ∈ theory D x)
    (hdoub :
      let A₁ := splitLowerConst (surfaceLowerConst Q E_surf d_vol) B d_m
      le (two * ((A₁ * pw two (phi q)) * (A₁ * pw two (phi q)) *
          modOneMertensConst q * modOneMertensConst q * E₀ * quadTwistMertensConst q d * E₀))
        E₁ ∈ theory D x)
    (table : productTable D x g W u A F I J r E K Xc a)
    (lift : WeightedSelection.repeats D x g natEulerTable modOnePrimeSelector h I
      (inst2 dyadicEulerSchedule zero E₁) (var 0) q (phi q))
    (order : sorted D x u K)
    (size : ∀ l, lt l E ∈ theory D x → le one (inst2 u l (var 0)) ∈ theory D x)
    (vol : ∀ v, le one v ∈ theory D x →
      le v (surfaceLowerConst Q E_surf d_vol * pw two E₁) ∈ theory D x →
      close (E_surf * surface v d_vol)
        (Q * ReciprocalThreshold.count unitWeight u K (var 0) v) (P * v) ∈ theory D x)
    (cut : le I J ∈ theory D x)
    (copies : boundedCopies D x b J J (var 0) d_m)
    (missing : ∀ i, lt i J ∈ theory D x → le I i ∈ theory D x →
      admissible D x B (inst2 b i (var 0)) (inst2 g i (var 0))) :
    le (pw two (monus (pw two (pred E₀)) one * E₀ * width X Y M))
       (ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d q))) ∈ theory D x := by
  let C := surfaceLowerConst Q E_surf d_vol
  let A₁ := splitLowerConst C B d_m
  have hC : le one C ∈ theory D x := by ipra_derive [hQ]; exact BinaryDamping.surfaceLowerConst_ge_one hQ
  have hA₁ : le one A₁ ∈ theory D x := by ipra_derive [hC]; exact splitLowerConst_ge_one hC
  have hblocks : le E₁ (two * (two + E₁)) ∈ theory D x :=
    of_derivation .nil (le_trans (le_add_left E₁ two)
      (le_congr (one_mul (two + E₁)) (.eqRefl _) (mul_le_mul_right _ one_le_two_sb)))
  have hlow := table.split_lower_of_surface_close lift order size hP hQ hd_vol vol cut copies missing hblocks
  exact quadTwist_singleWindow_le_layers (A₁ := A₁) hx hxy hq hd hodd hcop hE₀ hE₀₁ h1M hMY hA₁ hdoub hlow

/-- Lower-only geometric-shell quadratic-twist layer bound from two per-shell
`productTable` surface-error volume brackets (`modOnePrimeSelector` and `quadSplitPrimeSelector`). -/
theorem quadTwist_geomShell_of_surface_close {D : PRAModel} {x : D.V}
    {h_H g_H W_H u_H b_H h_S g_S W_S u_S b_S : PTm 2}
    {A_H F_H A_S F_S : PTm 3}
    {X Y E₀ S q d B_H d_H P_H Q_H E_surfH d_volH B_S d_S P_S Q_S E_surfS d_volS : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hq : le one q ∈ theory D x) (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x) (hcop : (gcd q d ≐ one) ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hPH : le one P_H ∈ theory D x) (hQH : le one Q_H ∈ theory D x) (hdvH : le one d_volH ∈ theory D x)
    (hPS : le one P_S ∈ theory D x) (hQS : le one Q_S ∈ theory D x) (hdvS : le one d_volS ∈ theory D x)
    (hSY :
      let A₀ := splitLowerConst (surfaceLowerConst Q_S E_surfS d_volS) B_S d_S
      let A₁ := splitLowerConst (surfaceLowerConst Q_H E_surfH d_volH) B_H d_H * pw two (phi q)
      let R := autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)
      le (pw two (E₀ * pw R S)) (succ Y) ∈ theory D x)
    (shell_H :
      let A₀ := splitLowerConst (surfaceLowerConst Q_S E_surfS d_volS) B_S d_S
      let A₁ := splitLowerConst (surfaceLowerConst Q_H E_surfH d_volH) B_H d_H * pw two (phi q)
      let R := autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)
      ∀ k, le k S ∈ theory D x →
        ∃ I J r E K Xc a : PTm 1,
          productTable D x g_H W_H u_H A_H F_H I J r E K Xc a ∧
          WeightedSelection.repeats D x g_H natEulerTable modOnePrimeSelector h_H I
            (inst2 geomEulerSchedule k (pairT E₀ R)) (var 0) q (phi q) ∧
          sorted D x u_H K ∧
          (∀ l, lt l E ∈ theory D x → le one (inst2 u_H l (var 0)) ∈ theory D x) ∧
          (∀ v, le one v ∈ theory D x →
            le v (surfaceLowerConst Q_H E_surfH d_volH * pw two (E₀ * pw R k)) ∈ theory D x →
            close (E_surfH * surface v d_volH)
              (Q_H * ReciprocalThreshold.count unitWeight u_H K (var 0) v) (P_H * v) ∈ theory D x) ∧
          le I J ∈ theory D x ∧
          boundedCopies D x b_H J J (var 0) d_H ∧
          (∀ i, lt i J ∈ theory D x → le I i ∈ theory D x →
            admissible D x B_H (inst2 b_H i (var 0)) (inst2 g_H i (var 0))))
    (shell_S :
      let A₀ := splitLowerConst (surfaceLowerConst Q_S E_surfS d_volS) B_S d_S
      let A₁ := splitLowerConst (surfaceLowerConst Q_H E_surfH d_volH) B_H d_H * pw two (phi q)
      let R := autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)
      ∀ k, le k S ∈ theory D x →
        ∃ I J r E K Xc a : PTm 1,
          productTable D x g_S W_S u_S A_S F_S I J r E K Xc a ∧
          WeightedSelection.repeats D x g_S natEulerTable quadSplitPrimeSelector h_S I
            (inst2 geomEulerSchedule k (pairT E₀ R)) (var 0) (pairT d q) (two * phi q) ∧
          sorted D x u_S K ∧
          (∀ l, lt l E ∈ theory D x → le one (inst2 u_S l (var 0)) ∈ theory D x) ∧
          (∀ v, le one v ∈ theory D x →
            le v (surfaceLowerConst Q_S E_surfS d_volS * pw two (E₀ * pw R k)) ∈ theory D x →
            close (E_surfS * surface v d_volS)
              (Q_S * ReciprocalThreshold.count unitWeight u_S K (var 0) v) (P_S * v) ∈ theory D x) ∧
          le I J ∈ theory D x ∧
          boundedCopies D x b_S J J (var 0) d_S ∧
          (∀ i, lt i J ∈ theory D x → le I i ∈ theory D x →
            admissible D x B_S (inst2 b_S i (var 0)) (inst2 g_S i (var 0)))) :
    let A₀ := splitLowerConst (surfaceLowerConst Q_S E_surfS d_volS) B_S d_S
    let A₁ := splitLowerConst (surfaceLowerConst Q_H E_surfH d_volH) B_H d_H * pw two (phi q)
    le (pw two (geomShellGainSum X Y E₀
          (autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)) S))
       (ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d q))) ∈ theory D x := by
  intro A₀ A₁
  have hCS : le one (surfaceLowerConst Q_S E_surfS d_volS) ∈ theory D x := by
    ipra_derive [hQS]; exact BinaryDamping.surfaceLowerConst_ge_one hQS
  have hCH : le one (surfaceLowerConst Q_H E_surfH d_volH) ∈ theory D x := by
    ipra_derive [hQH]; exact BinaryDamping.surfaceLowerConst_ge_one hQH
  have hA₀ : le one A₀ ∈ theory D x := by ipra_derive [hCS]; exact splitLowerConst_ge_one hCS
  have hA₁ : le one A₁ ∈ theory D x := by
    ipra_derive [hCH]
    exact le_congr (one_mul one) (.eqRefl _)
      (Common.mul_le_mul (splitLowerConst_ge_one hCH) (pw_one_le one_le_two_sb (phi q)))
  refine quadTwist_geomShell_le_layers (A₀ := A₀) (A₁ := A₁) hx hxy hq hd hodd hcop hE₀ hA₀ hA₁ hSY ?_ ?_
  · intro k hk
    obtain ⟨I, J, r, E, K, Xc, a, table, lift, order, size, vol, cut, copies, missing⟩ := shell_H k hk
    have hlow := geomSchedule_low_of_surface_close table lift order size hPH hQH hdvH vol cut copies missing
    ipra_derive [hd, hlow]
    exact low_copModOne_of_low_modOne hd hlow
  · intro k hk
    obtain ⟨I, J, r, E, K, Xc, a, table, lift, order, size, vol, cut, copies, missing⟩ := shell_S k hk
    exact geomSchedule_low_of_surface_close table lift order size hPS hQS hdvS vol cut copies missing

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
