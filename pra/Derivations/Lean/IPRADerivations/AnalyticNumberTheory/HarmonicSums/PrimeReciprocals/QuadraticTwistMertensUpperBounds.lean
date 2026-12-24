import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ComplementarySplitEstimates
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CoprimeResidueMertensUpperBounds
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CrtProductSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticOrthogonality
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.TwistedResidue

/-! # Unconditional quadratic-twist progression Mertens upper bound (`up_S`) in pure iPRA

Instantiates the general `periodicCoprimeAction` sieve engine from
`CoprimeResidueMertensUpperBounds` at modulus `M₀ = q * d` and rank `r = two * phi q`
for `1 ≤ q`, odd prime `d`, and `gcd q d = 1` (matching `PrimeRemainderCenterName.source q d`):

1. **Section 1**: Selectors on `natEulerTable` with parameter `pairT d q` matching
   `PrimeRemainderWindowPrimeLayers.primeBase`:
   - `copModOnePrimeSelector`: primes `p ≡ 1 (mod q)` with `gcd p d = 1` (`H \ {d}`);
   - `quadSplitPrimeSelector`: primes `p ≡ 1 (mod q)` with `gcd p d = 1` and `rb d p = 1` (`Sel`, where `twistedResidue = 0`);
   - `quadInertPrimeSelector`: primes `p ≡ 1 (mod q)` with `gcd p d = 1` and `rb d p = 0` (`G`, where `twistedResidue = 2`).
   Proves covering (`copModOne_covered_by_split_and_inert`, `copModOne_weight_cover_le`,
   `copModOne_windowWeight_cover_le`), `twistedResidue` evaluations (`twistedResidue_of_quadSplit`,
   `twistedResidue_of_quadInert`), and `modOnePrime_weight_le_two_mul_copModOne`.
2. **Section 2**: Balanced `(q * d)`-periodic action of rank `two * phi q` pairing
   `ReducedResidues.{unitRank, label}` mod `q` with `1 ∸ GaussLemma.rb d ·` mod `d`,
   with every complete-period fiber shown equal to `half d` via `sum_shift_balance`,
   `GRH.crt_fiber_sum`, and `GRH.quad_orth_{pos, neg}` (`quadTwist_fiber_eq_half`).
3. **Section 3**: Model-point and pure embedded iPRA (`Γ ⊢[PRAAx]`) unconditional `up_S`
   Mertens upper bound (`quadSplitPrime_weight_mertens_upper`) via
   `ModelCompleteness.pra_of_models`, plus `dyadicEulerSchedule` and `geomEulerSchedule`
   corollaries.

No direct `GRH/` or `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open FactorVector (subst_isP)
open GeneratedModels (theory of_derivation mem_imp_iff mem_neg_iff mem_and_iff mem_or_iff)
open GeneratedModels.TermHull (bounded_iff)
open ModelCompleteness (PRAModel pra_of_models)
open Primes (prime)
open RationalFiniteSum (dyadicCost)
open Totient (phi)
open Valuation (isP isP_01 prime_of_isP isP_of_prime)
open WeightedSelection (base denominator weight selected)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)
open LeanProofs.IPRA.AnalyticNumberTheory.TwistedResidue (twistedResidue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Local arithmetic, substitution, and bit-pairing helpers
-- ============================================================================

private theorem le_of_succ_le_succ_qt {a b : PTm n} (h : Γ ⊢[PRAAx] le (succ a) (succ b)) :
    Γ ⊢[PRAAx] le a b :=
  (succ_monus_succ a b).eqSymm.eqTrans h

private theorem le_of_eq_qt {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] le a b :=
  le_congr (.eqRefl a) h (le_refl a)

private theorem succ_pred_of_pos_qt {a : PTm n} (h : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] succ (pred a) ≐ a :=
  (Common.pos_of_one_le h).eqSymm

private theorem add_monus_of_le_qt {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] a + monus b a ≐ b :=
  (add_comm a (monus b a)).eqTrans
    ((monus_max b a).eqTrans ((congrAdd h (.eqRefl b)).eqTrans (zero_add b)))

private theorem one_mul_one_add_one_qt : Γ ⊢[PRAAx] one * (one + one) ≐ two := by
  ipra_ring

private theorem shift_mul_qt (a b : PTm n) : Syn.shift (a * b) = Syn.shift a * Syn.shift b := by
  simp only [Syn.shift, PTm.subst_mul]

private theorem subst_two_qt {m : ℕ} (σ : Fin n → PTm m) : Syn.subst σ two = two := by
  simp only [two, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_isP_eq_one_qt {m : ℕ} (σ : Fin 1 → PTm m) (t : PTm 1) :
    (isP t ≐ one).subst σ = (isP (Syn.subst σ t) ≐ one) := by
  rw [Fm.subst_eq, subst_isP, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem coprime_mul_right_left_qt {c q d : PTm n}
    (h : Γ ⊢[PRAAx] gcd c (q * d) ≐ one) : Γ ⊢[PRAAx] gcd c q ≐ one :=
  Gcd.coprime_symm (DiophantineNumberTheory.Coprime.coprime_factor_right
    ((Gcd.congrGcd (mul_comm d q) (.eqRefl c)).eqTrans (Gcd.coprime_symm h)))

private theorem coprime_mul_right_right_qt {c q d : PTm n}
    (h : Γ ⊢[PRAAx] gcd c (q * d) ≐ one) : Γ ⊢[PRAAx] gcd c d ≐ one :=
  Gcd.coprime_symm (DiophantineNumberTheory.Coprime.coprime_factor_right (Gcd.coprime_symm h))

private theorem subst_var_id_1_qt (t : PTm 1) : Syn.subst (![var 0] : Fin 1 → PTm 1) t = t := by
  have h : (![var 0] : Fin 1 → PTm 1) = var := by
    funext i; fin_cases i; rfl
  rw [h, Syn.subst_id]

private theorem subst_lift2_qt (t : PTm 1) (a : PTm 1) :
    Syn.subst ![a, var 0] (Syn.subst (![var 1] : Fin 1 → PTm 2) t) = t := by
  rw [Syn.subst_subst]
  have h : (fun i : Fin 1 => Syn.subst ![a, var 0] ((![var 1] : Fin 1 → PTm 2) i)) = ![var 0] := by
    funext i; fin_cases i; rfl
  exact (congrArg (fun σ => Syn.subst σ t) h).trans (subst_var_id_1_qt t)

private theorem subst_lift2_var1_qt (t : PTm 1) (a : PTm 2) :
    Syn.subst ![a, var 1] (Syn.subst (![var 1] : Fin 1 → PTm 2) t) = Syn.shift t := by
  rw [Syn.subst_subst]
  have h : (fun i : Fin 1 => Syn.subst ![a, var 1] ((![var 1] : Fin 1 → PTm 2) i)) =
      fun i : Fin 1 => var i.succ := by
    funext i; fin_cases i; rfl
  exact congrArg (fun σ => Syn.subst σ t) h

private theorem subst_lift3_qt (t : PTm 1) (a b : PTm 1) :
    Syn.subst ![a, b, var 0] (Syn.subst (![var 2] : Fin 1 → PTm 3) t) = t := by
  rw [Syn.subst_subst]
  have h : (fun i : Fin 1 => Syn.subst ![a, b, var 0] ((![var 2] : Fin 1 → PTm 3) i)) = ![var 0] := by
    funext i; fin_cases i; rfl
  exact (congrArg (fun σ => Syn.subst σ t) h).trans (subst_var_id_1_qt t)

private theorem subst_lift3_var1_qt (t : PTm 1) (a b : PTm 2) :
    Syn.subst ![a, b, var 1] (Syn.subst (![var 2] : Fin 1 → PTm 3) t) = Syn.shift t := by
  rw [Syn.subst_subst]
  have h : (fun i : Fin 1 => Syn.subst ![a, b, var 1] ((![var 2] : Fin 1 → PTm 3) i)) =
      fun i : Fin 1 => var i.succ := by
    funext i; fin_cases i; rfl
  exact congrArg (fun σ => Syn.subst σ t) h

private theorem subst_rb_qt {m : ℕ} (σ : Fin n → PTm m) (p a : PTm n) :
    Syn.subst σ (rb p a) = rb (Syn.subst σ p) (Syn.subst σ a) := by
  simp only [rb, BoundedReflection.exB, BoundedReflection.allB,
    PTm.subst_monus, PTm.subst_succ, ConciseIPRA.PTm.subst_zero, subst_ap2, subst_pairT]

private theorem subst_sel_qt {m : ℕ} (σ : Fin n → PTm m) (K : PTm 2) (r P p : PTm n) :
    Syn.subst σ (FilteredEnumeration.sel K r P p) =
      FilteredEnumeration.sel K (Syn.subst σ r) (Syn.subst σ P) (Syn.subst σ p) := by
  simp only [FilteredEnumeration.sel, BoundedReflection.wit, BoundedReflection.nB,
    subst_ap2, subst_pairT]

private theorem congrRb_qt {p p' a a' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (ha : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] rb p a ≐ rb p' a' := by
  unfold rb BoundedReflection.exB BoundedReflection.allB
  exact congrMonus (.eqRefl one) (congrAp2 (prodF _) hp (Common.congrPairT hp ha))

private theorem rank_congr_qt (K : PTm 2) {x x' p p' : PTm n}
    (hx : Γ ⊢[PRAAx] x ≐ x') (hp : Γ ⊢[PRAAx] p ≐ p') :
    Γ ⊢[PRAAx] FilteredEnumeration.rank K x p ≐ FilteredEnumeration.rank K x' p' :=
  congrAp2 (sumF (BoundedReflection.sgB K)) hx hp

private theorem rem_two_cases (j : PTm n) : Γ ⊢[PRAAx] (rem j two ≐ zero) ⋎ (rem j two ≐ one) := by
  have hlt : Γ ⊢[PRAAx] lt (rem j two) two := (div_mod_at (x := j) (Common.pos_of_one_le Common.one_le_two)).andE₂
  refine .orE (zero_or_succ (rem j two)) (.orI₁ Prf.hyp0) (.orI₂ ?_)
  have h0 : ((rem j two ≐ succ (pred (rem j two))) :: Γ) ⊢[PRAAx] le (pred (rem j two)) zero :=
    le_of_succ_le_succ_qt (le_of_succ_le_succ_qt (le_congr (congrSucc Prf.hyp0) (.eqRefl two) hlt.wk))
  exact Prf.hyp0.eqTrans (congrSucc ((monus_zero _).eqSymm.eqTrans h0))

private theorem rem_two_pair (k : PTm n) {b : PTm n} (hb : Γ ⊢[PRAAx] lt b two) :
    Γ ⊢[PRAAx] rem (two * k + b) two ≐ b :=
  Multiplicative.rem_eq' (M := two) (q := k) (r := b) (Common.pos_of_one_le Common.one_le_two) (.eqRefl _) hb

private theorem quo_two_pair (k : PTm n) {b : PTm n} (hb : Γ ⊢[PRAAx] lt b two) :
    Γ ⊢[PRAAx] quo (two * k + b) two ≐ k :=
  Totient.quo_eq (M := two) (q := k) (r := b) (Common.pos_of_one_le Common.one_le_two) (.eqRefl _) hb

private theorem two_mul_add_lt {k b P : PTm n}
    (hk : Γ ⊢[PRAAx] lt k P) (hb : Γ ⊢[PRAAx] lt b two) :
    Γ ⊢[PRAAx] lt (two * k + b) (two * P) := by
  have h1 : Γ ⊢[PRAAx] le (succ (two * k + b)) (two * k + two) :=
    le_congr (add_succ (two * k) b) (.eqRefl _) (add_le_add_left (two * k) hb)
  have h2 : Γ ⊢[PRAAx] two * k + two ≐ two * succ k := by ipra_ring
  exact le_trans (le_congr (.eqRefl _) h2 h1) (mul_le_mul_left two hk)

private theorem quo_two_lt_of_lt {j P : PTm n} (hj : Γ ⊢[PRAAx] lt j (two * P)) :
    Γ ⊢[PRAAx] lt (quo j two) P := by
  have hdiv : Γ ⊢[PRAAx] j ≐ two * quo j two + rem j two :=
    (div_mod_at (x := j) (Common.pos_of_one_le Common.one_le_two)).andE₁
  refine .orE (lt_or_le (quo j two) P) Prf.hyp0 ?_
  have h1 : (le P (quo j two) :: Γ) ⊢[PRAAx] le (two * P) (two * quo j two) :=
    mul_le_mul_left two Prf.hyp0
  have h2 : (le P (quo j two) :: Γ) ⊢[PRAAx] le (two * quo j two) j :=
    le_congr (.eqRefl _) hdiv.wk.eqSymm (le_add_right _ _)
  exact le_lt_absurd _ (le_trans h1 h2) hj.wk

private theorem eq_of_bit_eq {a b : PTm n}
    (h : Γ ⊢[PRAAx] monus one (eqb a b) ≐ zero) : Γ ⊢[PRAAx] a ≐ b :=
  Common.eq_of_eqb_ne (.impI (BoundedReflection.one_ne_zero _
    (((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (monus_zero one)).eqSymm.eqTrans h.wk)))

private abbrev bitXor (u v : PTm n) : PTm n := monus one (eqb (monus one u) v)

private theorem subst_bitXor_qt {m : ℕ} (σ : Fin n → PTm m) (u v : PTm n) :
    Syn.subst σ (bitXor u v) = bitXor (Syn.subst σ u) (Syn.subst σ v) := by
  simp only [bitXor, PTm.subst_monus, subst_eqb, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem bitXor_lt_two (u v : PTm n) : Γ ⊢[PRAAx] lt (bitXor u v) two :=
  Common.succ_le_succ (Common.monus_le_self one _)

private theorem bitXor_one_left (v : PTm n) (hv : Γ ⊢[PRAAx] (v ≐ zero) ⋎ (v ≐ one)) :
    Γ ⊢[PRAAx] bitXor one v ≐ v := by
  unfold bitXor
  refine .orE hv ?_ ?_
  · exact (congrMonus (.eqRefl one)
      ((Common.congrEqb (monus_self one) Prf.hyp0).eqTrans (eqb_of_eq (.eqRefl zero)))).eqTrans
      ((monus_self one).eqTrans Prf.hyp0.eqSymm)
  · exact (congrMonus (.eqRefl one)
      ((Common.congrEqb (monus_self one) Prf.hyp0).eqTrans
        DiophantineNumberTheory.ResidueCharacter.eqb_zero_one)).eqTrans
      ((monus_zero one).eqTrans Prf.hyp0.eqSymm)

private theorem bitXor_assoc (u v w : PTm n)
    (hu : Γ ⊢[PRAAx] (u ≐ zero) ⋎ (u ≐ one))
    (hv : Γ ⊢[PRAAx] (v ≐ zero) ⋎ (v ≐ one))
    (hw : Γ ⊢[PRAAx] (w ≐ zero) ⋎ (w ≐ one)) :
    Γ ⊢[PRAAx] bitXor (eqb u v) w ≐ bitXor u (bitXor v w) := by
  refine .orE hu ?_ ?_
  · refine .orE hv.wk ?_ ?_
    · refine .orE hw.wk.wk ?_ ?_
      · -- u=0, v=0, w=0 -> 0 = 0
        exact ((congrMonus (.eqRefl one) (Common.congrEqb
          (congrMonus (.eqRefl one) ((Common.congrEqb Prf.hyp2 Prf.hyp1).eqTrans (eqb_of_eq (.eqRefl zero))))
          Prf.hyp0)).eqTrans
          ((congrMonus (.eqRefl one) ((Common.congrEqb (monus_self one) (.eqRefl zero)).eqTrans
            (eqb_of_eq (.eqRefl zero)))).eqTrans (monus_self one))).eqTrans
          ((congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) Prf.hyp2)
            (congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) Prf.hyp1) Prf.hyp0)))).eqTrans
            ((congrMonus (.eqRefl one) (Common.congrEqb (monus_zero one)
              (congrMonus (.eqRefl one) ((Common.congrEqb (monus_zero one) (.eqRefl zero)).eqTrans
                DiophantineNumberTheory.ResidueCharacter.eqb_one_zero)))).eqTrans
            ((congrMonus (.eqRefl one) (Common.congrEqb (.eqRefl one) (monus_zero one))).eqTrans
            ((congrMonus (.eqRefl one) (eqb_of_eq (.eqRefl one))).eqTrans (monus_self one))))).eqSymm
      · -- u=0, v=0, w=1 -> 1 = 1
        exact ((congrMonus (.eqRefl one) (Common.congrEqb
          (congrMonus (.eqRefl one) ((Common.congrEqb Prf.hyp2 Prf.hyp1).eqTrans (eqb_of_eq (.eqRefl zero))))
          Prf.hyp0)).eqTrans
          ((congrMonus (.eqRefl one) ((Common.congrEqb (monus_self one) (.eqRefl one)).eqTrans
            DiophantineNumberTheory.ResidueCharacter.eqb_zero_one)).eqTrans (monus_zero one))).eqTrans
          ((congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) Prf.hyp2)
            (congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) Prf.hyp1) Prf.hyp0)))).eqTrans
            ((congrMonus (.eqRefl one) (Common.congrEqb (monus_zero one)
              (congrMonus (.eqRefl one) ((Common.congrEqb (monus_zero one) (.eqRefl one)).eqTrans
                (eqb_of_eq (.eqRefl one)))))).eqTrans
            ((congrMonus (.eqRefl one) (Common.congrEqb (.eqRefl one) (monus_self one))).eqTrans
            ((congrMonus (.eqRefl one) DiophantineNumberTheory.ResidueCharacter.eqb_one_zero).eqTrans (monus_zero one))))).eqSymm
    · refine .orE hw.wk.wk ?_ ?_
      · -- u=0, v=1, w=0 -> 1 = 1
        exact ((congrMonus (.eqRefl one) (Common.congrEqb
          (congrMonus (.eqRefl one) ((Common.congrEqb Prf.hyp2 Prf.hyp1).eqTrans
            DiophantineNumberTheory.ResidueCharacter.eqb_zero_one))
          Prf.hyp0)).eqTrans
          ((congrMonus (.eqRefl one) ((Common.congrEqb (monus_zero one) (.eqRefl zero)).eqTrans
            DiophantineNumberTheory.ResidueCharacter.eqb_one_zero)).eqTrans (monus_zero one))).eqTrans
          ((congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) Prf.hyp2)
            (congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) Prf.hyp1) Prf.hyp0)))).eqTrans
            ((congrMonus (.eqRefl one) (Common.congrEqb (monus_zero one)
              (congrMonus (.eqRefl one) ((Common.congrEqb (monus_self one) (.eqRefl zero)).eqTrans
                (eqb_of_eq (.eqRefl zero)))))).eqTrans
            ((congrMonus (.eqRefl one) (Common.congrEqb (.eqRefl one) (monus_self one))).eqTrans
            ((congrMonus (.eqRefl one) DiophantineNumberTheory.ResidueCharacter.eqb_one_zero).eqTrans (monus_zero one))))).eqSymm
      · -- u=0, v=1, w=1 -> 0 = 0
        exact ((congrMonus (.eqRefl one) (Common.congrEqb
          (congrMonus (.eqRefl one) ((Common.congrEqb Prf.hyp2 Prf.hyp1).eqTrans
            DiophantineNumberTheory.ResidueCharacter.eqb_zero_one))
          Prf.hyp0)).eqTrans
          ((congrMonus (.eqRefl one) ((Common.congrEqb (monus_zero one) (.eqRefl one)).eqTrans
            (eqb_of_eq (.eqRefl one)))).eqTrans (monus_self one))).eqTrans
          ((congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) Prf.hyp2)
            (congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) Prf.hyp1) Prf.hyp0)))).eqTrans
            ((congrMonus (.eqRefl one) (Common.congrEqb (monus_zero one)
              (congrMonus (.eqRefl one) ((Common.congrEqb (monus_self one) (.eqRefl one)).eqTrans
                DiophantineNumberTheory.ResidueCharacter.eqb_zero_one)))).eqTrans
            ((congrMonus (.eqRefl one) (Common.congrEqb (.eqRefl one) (monus_zero one))).eqTrans
            ((congrMonus (.eqRefl one) (eqb_of_eq (.eqRefl one))).eqTrans (monus_self one))))).eqSymm
  · refine .orE hv.wk ?_ ?_
    · refine .orE hw.wk.wk ?_ ?_
      · -- u=1, v=0, w=0 -> 1 = 1
        exact ((congrMonus (.eqRefl one) (Common.congrEqb
          (congrMonus (.eqRefl one) ((Common.congrEqb Prf.hyp2 Prf.hyp1).eqTrans
            DiophantineNumberTheory.ResidueCharacter.eqb_one_zero))
          Prf.hyp0)).eqTrans
          ((congrMonus (.eqRefl one) ((Common.congrEqb (monus_zero one) (.eqRefl zero)).eqTrans
            DiophantineNumberTheory.ResidueCharacter.eqb_one_zero)).eqTrans (monus_zero one))).eqTrans
          ((congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) Prf.hyp2)
            (congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) Prf.hyp1) Prf.hyp0)))).eqTrans
            ((congrMonus (.eqRefl one) (Common.congrEqb (monus_self one)
              (congrMonus (.eqRefl one) ((Common.congrEqb (monus_zero one) (.eqRefl zero)).eqTrans
                DiophantineNumberTheory.ResidueCharacter.eqb_one_zero)))).eqTrans
            ((congrMonus (.eqRefl one) (Common.congrEqb (.eqRefl zero) (monus_zero one))).eqTrans
            ((congrMonus (.eqRefl one) DiophantineNumberTheory.ResidueCharacter.eqb_zero_one).eqTrans (monus_zero one))))).eqSymm
      · -- u=1, v=0, w=1 -> 0 = 0
        exact ((congrMonus (.eqRefl one) (Common.congrEqb
          (congrMonus (.eqRefl one) ((Common.congrEqb Prf.hyp2 Prf.hyp1).eqTrans
            DiophantineNumberTheory.ResidueCharacter.eqb_one_zero))
          Prf.hyp0)).eqTrans
          ((congrMonus (.eqRefl one) ((Common.congrEqb (monus_zero one) (.eqRefl one)).eqTrans
            (eqb_of_eq (.eqRefl one)))).eqTrans (monus_self one))).eqTrans
          ((congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) Prf.hyp2)
            (congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) Prf.hyp1) Prf.hyp0)))).eqTrans
            ((congrMonus (.eqRefl one) (Common.congrEqb (monus_self one)
              (congrMonus (.eqRefl one) ((Common.congrEqb (monus_zero one) (.eqRefl one)).eqTrans
                (eqb_of_eq (.eqRefl one)))))).eqTrans
            ((congrMonus (.eqRefl one) (Common.congrEqb (.eqRefl zero) (monus_self one))).eqTrans
            ((congrMonus (.eqRefl one) (eqb_of_eq (.eqRefl zero))).eqTrans (monus_self one))))).eqSymm
    · refine .orE hw.wk.wk ?_ ?_
      · -- u=1, v=1, w=0 -> 0 = 0
        exact ((congrMonus (.eqRefl one) (Common.congrEqb
          (congrMonus (.eqRefl one) ((Common.congrEqb Prf.hyp2 Prf.hyp1).eqTrans (eqb_of_eq (.eqRefl one))))
          Prf.hyp0)).eqTrans
          ((congrMonus (.eqRefl one) ((Common.congrEqb (monus_self one) (.eqRefl zero)).eqTrans
            (eqb_of_eq (.eqRefl zero)))).eqTrans (monus_self one))).eqTrans
          ((congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) Prf.hyp2)
            (congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) Prf.hyp1) Prf.hyp0)))).eqTrans
            ((congrMonus (.eqRefl one) (Common.congrEqb (monus_self one)
              (congrMonus (.eqRefl one) ((Common.congrEqb (monus_self one) (.eqRefl zero)).eqTrans
                (eqb_of_eq (.eqRefl zero)))))).eqTrans
            ((congrMonus (.eqRefl one) (Common.congrEqb (.eqRefl zero) (monus_self one))).eqTrans
            ((congrMonus (.eqRefl one) (eqb_of_eq (.eqRefl zero))).eqTrans (monus_self one))))).eqSymm
      · -- u=1, v=1, w=1 -> 1 = 1
        exact ((congrMonus (.eqRefl one) (Common.congrEqb
          (congrMonus (.eqRefl one) ((Common.congrEqb Prf.hyp2 Prf.hyp1).eqTrans (eqb_of_eq (.eqRefl one))))
          Prf.hyp0)).eqTrans
          ((congrMonus (.eqRefl one) ((Common.congrEqb (monus_self one) (.eqRefl one)).eqTrans
            DiophantineNumberTheory.ResidueCharacter.eqb_zero_one)).eqTrans (monus_zero one))).eqTrans
          ((congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) Prf.hyp2)
            (congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) Prf.hyp1) Prf.hyp0)))).eqTrans
            ((congrMonus (.eqRefl one) (Common.congrEqb (monus_self one)
              (congrMonus (.eqRefl one) ((Common.congrEqb (monus_self one) (.eqRefl one)).eqTrans
                DiophantineNumberTheory.ResidueCharacter.eqb_zero_one)))).eqTrans
            ((congrMonus (.eqRefl one) (Common.congrEqb (.eqRefl zero) (monus_zero one))).eqTrans
            ((congrMonus (.eqRefl one) DiophantineNumberTheory.ResidueCharacter.eqb_zero_one).eqTrans (monus_zero one))))).eqSymm

private theorem mul_eq_one_iff_bits {M : PRAModel} {x : M.V} {a b : PTm 1}
    (ha : (a ≐ zero) ∈ theory M x ∨ (a ≐ one) ∈ theory M x)
    (hb : (b ≐ zero) ∈ theory M x ∨ (b ≐ one) ∈ theory M x) :
    (a * b ≐ one) ∈ theory M x ↔ (a ≐ one) ∈ theory M x ∧ (b ≐ one) ∈ theory M x := by
  constructor
  · intro h
    rcases ha with ha0 | ha1
    · exfalso
      exact (show Fm.bot ∈ theory M x from by
        ipra_derive [ha0, h]
        exact BoundedReflection.one_ne_zero _
          (h.eqSymm.eqTrans ((congrMul ha0 (.eqRefl b)).eqTrans (zero_mul b))))
    · rcases hb with hb0 | hb1
      · exfalso
        exact (show Fm.bot ∈ theory M x from by
          ipra_derive [hb0, h]
          exact BoundedReflection.one_ne_zero _
            (h.eqSymm.eqTrans ((congrMul (.eqRefl a) hb0).eqTrans (mul_zero a))))
      · exact ⟨ha1, hb1⟩
  · rintro ⟨ha1, hb1⟩
    ipra_derive [ha1, hb1]
    exact (congrMul ha1 hb1).eqTrans (one_mul one)

private theorem monus_one_eq_zero_iff_one {M : PRAModel} {x : M.V} {a : PTm 1}
    (ha : (a ≐ zero) ∈ theory M x ∨ (a ≐ one) ∈ theory M x) :
    (monus one a ≐ zero) ∈ theory M x ↔ (a ≐ one) ∈ theory M x := by
  constructor
  · intro h
    rcases ha with ha0 | ha1
    · exfalso
      exact (show Fm.bot ∈ theory M x from by
        ipra_derive [ha0, h]
        exact BoundedReflection.one_ne_zero _
          ((monus_zero one).eqSymm.eqTrans ((congrMonus (.eqRefl one) ha0.eqSymm).eqTrans h)))
    · exact ha1
  · intro ha1
    ipra_derive [ha1]
    exact (congrMonus (.eqRefl one) ha1).eqTrans (monus_self one)

private theorem eqb_cases_mem {M : PRAModel} {x : M.V} (a b : PTm 1) :
    (eqb a b ≐ zero) ∈ theory M x ∨ (eqb a b ≐ one) ∈ theory M x :=
  mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (Common.eqb_zero_or_one a b))

private theorem eqb_eq_one_iff_mem {M : PRAModel} {x : M.V} (a b : PTm 1) :
    (eqb a b ≐ one) ∈ theory M x ↔ (a ≐ b) ∈ theory M x := by
  constructor
  · intro h; ipra_derive [h]; exact Common.eq_of_eqb h
  · intro h; ipra_derive [h]; exact eqb_of_eq h

private theorem gcd_distinct_primes {p d : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] prime d) (hne : Γ ⊢[PRAAx] neg (p ≐ d)) :
    Γ ⊢[PRAAx] gcd p d ≐ one := by
  refine .orE (lt_or_le p d) ?_ ?_
  · have hp1 : (lt p d :: Γ) ⊢[PRAAx] p ≐ succ (pred p) :=
      Common.pos_of_one_le (le_trans Common.one_le_two hp.wk.andE₁)
    exact (Gcd.congrGcd hp1 (.eqRefl d)).eqTrans
      (GRH.qo_unit_succ hd.wk (le_congr (congrSucc hp1) (.eqRefl d) Prf.hyp0))
  · have hgt : (le d p :: Γ) ⊢[PRAAx] lt d p := by
      refine .orE (lt_or_eq_of_le Prf.hyp0) Prf.hyp0 ?_
      exact .botE _ (hne.wk.wk.impE Prf.hyp0.eqSymm)
    have hd1 : (le d p :: Γ) ⊢[PRAAx] d ≐ succ (pred d) :=
      Common.pos_of_one_le (le_trans Common.one_le_two hd.wk.andE₁)
    exact Gcd.coprime_symm
      ((Gcd.congrGcd hd1 (.eqRefl p)).eqTrans
        (GRH.qo_unit_succ hp.wk (le_congr (congrSucc hd1) (.eqRefl p) hgt)))

-- ============================================================================
-- Section 1: Progression & quadratic-twist selectors on `natEulerTable`
-- Parameter convention: `z = pairT d q` (`d = fstT z`, `q = sndT z`).
-- ============================================================================

/-- Selector on `natEulerTable` for primes `p = i + 2 ≡ 1 (mod q)` with `gcd(p, d) = 1`. -/
def copModOnePrimeSelector : PTm 2 :=
  let p := succ (succ (var 0))
  monus one (isP p * eqb (rem p (sndT (var 1))) (rem one (sndT (var 1))) * eqb (gcd p (fstT (var 1))) one)

/-- Selector on `natEulerTable` for primes `p = i + 2 ≡ 1 (mod q)` split in `ℚ(√d)` (`rb d p = 1`). -/
def quadSplitPrimeSelector : PTm 2 :=
  let p := succ (succ (var 0))
  monus one (isP p * eqb (rem p (sndT (var 1))) (rem one (sndT (var 1))) * inst2 GRH.quadP p (fstT (var 1)))

/-- Selector on `natEulerTable` for primes `p = i + 2 ≡ 1 (mod q)` inert in `ℚ(√d)` (`rb d p = 0`). -/
def quadInertPrimeSelector : PTm 2 :=
  let p := succ (succ (var 0))
  monus one (isP p * eqb (rem p (sndT (var 1))) (rem one (sndT (var 1))) * inst2 GRH.quadM p (fstT (var 1)))

theorem copModOnePrimeSelector_at (i d q : PTm n) :
    Γ ⊢[PRAAx] inst2 copModOnePrimeSelector i (pairT d q) ≐
      monus one (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q) *
        eqb (gcd (succ (succ i)) d) one) := by
  have h1 : Syn.subst ![i, pairT d q] copModOnePrimeSelector =
      monus one (isP (succ (succ i)) *
        eqb (rem (succ (succ i)) (sndT (pairT d q))) (rem one (sndT (pairT d q))) *
        eqb (gcd (succ (succ i)) (fstT (pairT d q))) one) := by
    simp only [copModOnePrimeSelector, rem, subst_ap2, Gcd.subst_gcd,
      PTm.subst_monus, PTm.subst_mul, subst_eqb, subst_fstT, subst_sndT,
      PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT d q] copModOnePrimeSelector ≐ _
  rw [h1]
  have hd := fst_pair (Γ := Γ) d q
  have hq := snd_pair (Γ := Γ) d q
  exact congrMonus (.eqRefl one) (congrMul
    (congrMul (.eqRefl _) (Common.congrEqb (congrAp2 remF (.eqRefl _) hq) (congrAp2 remF (.eqRefl one) hq)))
    (Common.congrEqb (Gcd.congrGcd (.eqRefl _) hd) (.eqRefl one)))

theorem quadSplitPrimeSelector_at (i d q : PTm n) :
    Γ ⊢[PRAAx] inst2 quadSplitPrimeSelector i (pairT d q) ≐
      monus one (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q) *
        (eqb (gcd (succ (succ i)) d) one * rb d (succ (succ i)))) := by
  have h1 : Syn.subst ![i, pairT d q] quadSplitPrimeSelector =
      monus one (isP (succ (succ i)) *
        eqb (rem (succ (succ i)) (sndT (pairT d q))) (rem one (sndT (pairT d q))) *
        (eqb (gcd (succ (succ i)) (fstT (pairT d q))) one * rb (fstT (pairT d q)) (succ (succ i)))) := by
    unfold quadSplitPrimeSelector
    rw [PTm.subst_monus, PTm.subst_mul, PTm.subst_mul, subst_isP, subst_eqb, subst_inst2, GRH.inst2_quadP]
    simp only [rem, subst_ap2, subst_fstT, subst_sndT,
      PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT d q] quadSplitPrimeSelector ≐ _
  rw [h1]
  have hd := fst_pair (Γ := Γ) d q
  have hq := snd_pair (Γ := Γ) d q
  exact congrMonus (.eqRefl one) (congrMul
    (congrMul (.eqRefl _) (Common.congrEqb (congrAp2 remF (.eqRefl _) hq) (congrAp2 remF (.eqRefl one) hq)))
    (congrMul (Common.congrEqb (Gcd.congrGcd (.eqRefl _) hd) (.eqRefl one))
      (congrRb_qt hd (.eqRefl _))))

theorem quadInertPrimeSelector_at (i d q : PTm n) :
    Γ ⊢[PRAAx] inst2 quadInertPrimeSelector i (pairT d q) ≐
      monus one (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q) *
        (eqb (gcd (succ (succ i)) d) one * monus one (rb d (succ (succ i))))) := by
  have h1 : Syn.subst ![i, pairT d q] quadInertPrimeSelector =
      monus one (isP (succ (succ i)) *
        eqb (rem (succ (succ i)) (sndT (pairT d q))) (rem one (sndT (pairT d q))) *
        (eqb (gcd (succ (succ i)) (fstT (pairT d q))) one * monus one (rb (fstT (pairT d q)) (succ (succ i))))) := by
    unfold quadInertPrimeSelector
    rw [PTm.subst_monus, PTm.subst_mul, PTm.subst_mul, subst_isP, subst_eqb, subst_inst2, GRH.inst2_quadM]
    simp only [rem, subst_ap2, subst_fstT, subst_sndT,
      PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT d q] quadInertPrimeSelector ≐ _
  rw [h1]
  have hd := fst_pair (Γ := Γ) d q
  have hq := snd_pair (Γ := Γ) d q
  exact congrMonus (.eqRefl one) (congrMul
    (congrMul (.eqRefl _) (Common.congrEqb (congrAp2 remF (.eqRefl _) hq) (congrAp2 remF (.eqRefl one) hq)))
    (congrMul (Common.congrEqb (Gcd.congrGcd (.eqRefl _) hd) (.eqRefl one))
      (congrMonus (.eqRefl one) (congrRb_qt hd (.eqRefl _)))))

private theorem isP_cases_mem {M : PRAModel} {x : M.V} (a : PTm 1) :
    (isP a ≐ zero) ∈ theory M x ∨ (isP a ≐ one) ∈ theory M x :=
  mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (isP_01 a))

private theorem rb_cases_mem {M : PRAModel} {x : M.V} (d a : PTm 1) :
    (rb d a ≐ zero) ∈ theory M x ∨ (rb d a ≐ one) ∈ theory M x :=
  mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (GRH.qc_rb_cases d a))

theorem selected_copModOnePrimeSelector_iff {M : PRAModel} {x : M.V} (i d q : PTm 1) :
    selected M x copModOnePrimeSelector i (pairT d q) ↔
      (isP (succ (succ i)) ≐ one) ∈ theory M x ∧
      (rem (succ (succ i)) q ≐ rem one q) ∈ theory M x ∧
      (gcd (succ (succ i)) d ≐ one) ∈ theory M x := by
  unfold selected
  have hat := of_derivation (M := M) (x := x) .nil (copModOnePrimeSelector_at i d q)
  have heq_iff : (inst2 copModOnePrimeSelector i (pairT d q) ≐ zero) ∈ theory M x ↔
      (monus one (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q) *
        eqb (gcd (succ (succ i)) d) one) ≐ zero) ∈ theory M x :=
    ⟨fun h => by ipra_derive [hat, h]; exact hat.eqSymm.eqTrans h,
     fun h => by ipra_derive [hat, h]; exact hat.eqTrans h⟩
  have h12 : (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q) ≐ zero) ∈ theory M x ∨
      (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q) ≐ one) ∈ theory M x := by
    rcases isP_cases_mem (M := M) (x := x) (succ (succ i)) with h0 | h1
    · left; ipra_derive [h0]; exact (congrMul h0 (.eqRefl _)).eqTrans (zero_mul _)
    · rcases eqb_cases_mem (M := M) (x := x) (rem (succ (succ i)) q) (rem one q) with r0 | r1
      · left; ipra_derive [r0]; exact (congrMul (.eqRefl _) r0).eqTrans (mul_zero _)
      · right; ipra_derive [h1, r1]; exact (congrMul h1 r1).eqTrans (one_mul one)
  have h123 : (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q) *
        eqb (gcd (succ (succ i)) d) one ≐ zero) ∈ theory M x ∨
      (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q) *
        eqb (gcd (succ (succ i)) d) one ≐ one) ∈ theory M x := by
    rcases h12 with h0 | h1
    · left; ipra_derive [h0]; exact (congrMul h0 (.eqRefl _)).eqTrans (zero_mul _)
    · rcases eqb_cases_mem (M := M) (x := x) (gcd (succ (succ i)) d) one with g0 | g1
      · left; ipra_derive [g0]; exact (congrMul (.eqRefl _) g0).eqTrans (mul_zero _)
      · right; ipra_derive [h1, g1]; exact (congrMul h1 g1).eqTrans (one_mul one)
  rw [heq_iff, monus_one_eq_zero_iff_one h123,
    mul_eq_one_iff_bits h12 (eqb_cases_mem _ _),
    mul_eq_one_iff_bits (isP_cases_mem _) (eqb_cases_mem _ _),
    eqb_eq_one_iff_mem, eqb_eq_one_iff_mem]
  tauto

theorem selected_quadSplitPrimeSelector_iff {M : PRAModel} {x : M.V} (i d q : PTm 1) :
    selected M x quadSplitPrimeSelector i (pairT d q) ↔
      (isP (succ (succ i)) ≐ one) ∈ theory M x ∧
      (rem (succ (succ i)) q ≐ rem one q) ∈ theory M x ∧
      (gcd (succ (succ i)) d ≐ one) ∈ theory M x ∧
      (rb d (succ (succ i)) ≐ one) ∈ theory M x := by
  unfold selected
  have hat := of_derivation (M := M) (x := x) .nil (quadSplitPrimeSelector_at i d q)
  have heq_iff : (inst2 quadSplitPrimeSelector i (pairT d q) ≐ zero) ∈ theory M x ↔
      (monus one (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q) *
        (eqb (gcd (succ (succ i)) d) one * rb d (succ (succ i)))) ≐ zero) ∈ theory M x :=
    ⟨fun h => by ipra_derive [hat, h]; exact hat.eqSymm.eqTrans h,
     fun h => by ipra_derive [hat, h]; exact hat.eqTrans h⟩
  have h12 : (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q) ≐ zero) ∈ theory M x ∨
      (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q) ≐ one) ∈ theory M x := by
    rcases isP_cases_mem (M := M) (x := x) (succ (succ i)) with h0 | h1
    · left; ipra_derive [h0]; exact (congrMul h0 (.eqRefl _)).eqTrans (zero_mul _)
    · rcases eqb_cases_mem (M := M) (x := x) (rem (succ (succ i)) q) (rem one q) with r0 | r1
      · left; ipra_derive [r0]; exact (congrMul (.eqRefl _) r0).eqTrans (mul_zero _)
      · right; ipra_derive [h1, r1]; exact (congrMul h1 r1).eqTrans (one_mul one)
  have h34 : (eqb (gcd (succ (succ i)) d) one * rb d (succ (succ i)) ≐ zero) ∈ theory M x ∨
      (eqb (gcd (succ (succ i)) d) one * rb d (succ (succ i)) ≐ one) ∈ theory M x := by
    rcases eqb_cases_mem (M := M) (x := x) (gcd (succ (succ i)) d) one with g0 | g1
    · left; ipra_derive [g0]; exact (congrMul g0 (.eqRefl _)).eqTrans (zero_mul _)
    · rcases rb_cases_mem (M := M) (x := x) d (succ (succ i)) with b0 | b1
      · left; ipra_derive [b0]; exact (congrMul (.eqRefl _) b0).eqTrans (mul_zero _)
      · right; ipra_derive [g1, b1]; exact (congrMul g1 b1).eqTrans (one_mul one)
  have hall : (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q) *
        (eqb (gcd (succ (succ i)) d) one * rb d (succ (succ i))) ≐ zero) ∈ theory M x ∨
      (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q) *
        (eqb (gcd (succ (succ i)) d) one * rb d (succ (succ i))) ≐ one) ∈ theory M x := by
    rcases h12 with h0 | h1
    · left; ipra_derive [h0]; exact (congrMul h0 (.eqRefl _)).eqTrans (zero_mul _)
    · rcases h34 with k0 | k1
      · left; ipra_derive [k0]; exact (congrMul (.eqRefl _) k0).eqTrans (mul_zero _)
      · right; ipra_derive [h1, k1]; exact (congrMul h1 k1).eqTrans (one_mul one)
  rw [heq_iff, monus_one_eq_zero_iff_one hall, mul_eq_one_iff_bits h12 h34,
    mul_eq_one_iff_bits (isP_cases_mem _) (eqb_cases_mem _ _),
    mul_eq_one_iff_bits (eqb_cases_mem _ _) (rb_cases_mem _ _),
    eqb_eq_one_iff_mem, eqb_eq_one_iff_mem]
  tauto

theorem selected_quadInertPrimeSelector_iff {M : PRAModel} {x : M.V} (i d q : PTm 1) :
    selected M x quadInertPrimeSelector i (pairT d q) ↔
      (isP (succ (succ i)) ≐ one) ∈ theory M x ∧
      (rem (succ (succ i)) q ≐ rem one q) ∈ theory M x ∧
      (gcd (succ (succ i)) d ≐ one) ∈ theory M x ∧
      (rb d (succ (succ i)) ≐ zero) ∈ theory M x := by
  unfold selected
  have hat := of_derivation (M := M) (x := x) .nil (quadInertPrimeSelector_at i d q)
  have heq_iff : (inst2 quadInertPrimeSelector i (pairT d q) ≐ zero) ∈ theory M x ↔
      (monus one (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q) *
        (eqb (gcd (succ (succ i)) d) one * monus one (rb d (succ (succ i))))) ≐ zero) ∈ theory M x :=
    ⟨fun h => by ipra_derive [hat, h]; exact hat.eqSymm.eqTrans h,
     fun h => by ipra_derive [hat, h]; exact hat.eqTrans h⟩
  have h12 : (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q) ≐ zero) ∈ theory M x ∨
      (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q) ≐ one) ∈ theory M x := by
    rcases isP_cases_mem (M := M) (x := x) (succ (succ i)) with h0 | h1
    · left; ipra_derive [h0]; exact (congrMul h0 (.eqRefl _)).eqTrans (zero_mul _)
    · rcases eqb_cases_mem (M := M) (x := x) (rem (succ (succ i)) q) (rem one q) with r0 | r1
      · left; ipra_derive [r0]; exact (congrMul (.eqRefl _) r0).eqTrans (mul_zero _)
      · right; ipra_derive [h1, r1]; exact (congrMul h1 r1).eqTrans (one_mul one)
  have hmrb : (monus one (rb d (succ (succ i))) ≐ zero) ∈ theory M x ∨
      (monus one (rb d (succ (succ i))) ≐ one) ∈ theory M x := by
    rcases rb_cases_mem (M := M) (x := x) d (succ (succ i)) with b0 | b1
    · right; ipra_derive [b0]; exact (congrMonus (.eqRefl one) b0).eqTrans (monus_zero one)
    · left; ipra_derive [b1]; exact (congrMonus (.eqRefl one) b1).eqTrans (monus_self one)
  have h34 : (eqb (gcd (succ (succ i)) d) one * monus one (rb d (succ (succ i))) ≐ zero) ∈ theory M x ∨
      (eqb (gcd (succ (succ i)) d) one * monus one (rb d (succ (succ i))) ≐ one) ∈ theory M x := by
    rcases eqb_cases_mem (M := M) (x := x) (gcd (succ (succ i)) d) one with g0 | g1
    · left; ipra_derive [g0]; exact (congrMul g0 (.eqRefl _)).eqTrans (zero_mul _)
    · rcases hmrb with b0 | b1
      · left; ipra_derive [b0]; exact (congrMul (.eqRefl _) b0).eqTrans (mul_zero _)
      · right; ipra_derive [g1, b1]; exact (congrMul g1 b1).eqTrans (one_mul one)
  have hall : (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q) *
        (eqb (gcd (succ (succ i)) d) one * monus one (rb d (succ (succ i)))) ≐ zero) ∈ theory M x ∨
      (isP (succ (succ i)) * eqb (rem (succ (succ i)) q) (rem one q) *
        (eqb (gcd (succ (succ i)) d) one * monus one (rb d (succ (succ i)))) ≐ one) ∈ theory M x := by
    rcases h12 with h0 | h1
    · left; ipra_derive [h0]; exact (congrMul h0 (.eqRefl _)).eqTrans (zero_mul _)
    · rcases h34 with k0 | k1
      · left; ipra_derive [k0]; exact (congrMul (.eqRefl _) k0).eqTrans (mul_zero _)
      · right; ipra_derive [h1, k1]; exact (congrMul h1 k1).eqTrans (one_mul one)
  have hrb0 : (monus one (rb d (succ (succ i))) ≐ one) ∈ theory M x ↔
      (rb d (succ (succ i)) ≐ zero) ∈ theory M x := by
    constructor
    · intro h
      rcases rb_cases_mem (M := M) (x := x) d (succ (succ i)) with b0 | b1
      · exact b0
      · exfalso
        exact (show Fm.bot ∈ theory M x from by
          ipra_derive [b1, h]
          exact BoundedReflection.one_ne_zero _
            (h.eqSymm.eqTrans ((congrMonus (.eqRefl one) b1).eqTrans (monus_self one))))
    · intro b0
      ipra_derive [b0]
      exact (congrMonus (.eqRefl one) b0).eqTrans (monus_zero one)
  rw [heq_iff, monus_one_eq_zero_iff_one hall, mul_eq_one_iff_bits h12 h34,
    mul_eq_one_iff_bits (isP_cases_mem _) (eqb_cases_mem _ _),
    mul_eq_one_iff_bits (eqb_cases_mem _ _) hmrb,
    eqb_eq_one_iff_mem, eqb_eq_one_iff_mem, hrb0]
  tauto

theorem copModOne_covered_by_split_and_inert {M : PRAModel} {x : M.V} (i d q : PTm 1)
    (h : selected M x copModOnePrimeSelector i (pairT d q)) :
    selected M x quadSplitPrimeSelector i (pairT d q) ∨
      selected M x quadInertPrimeSelector i (pairT d q) := by
  rcases (selected_copModOnePrimeSelector_iff i d q).mp h with ⟨hp, hr, hg⟩
  rcases rb_cases_mem (M := M) (x := x) d (succ (succ i)) with b0 | b1
  · right; exact (selected_quadInertPrimeSelector_iff i d q).mpr ⟨hp, hr, hg, b0⟩
  · left; exact (selected_quadSplitPrimeSelector_iff i d q).mpr ⟨hp, hr, hg, b1⟩

theorem copModOne_weight_cover_le {M : PRAModel} {x : M.V} (N d q : PTm 1) :
    le (weight natEulerTable copModOnePrimeSelector N (pairT d q) *
          denominator natEulerTable N (pairT d q))
       (weight natEulerTable quadSplitPrimeSelector N (pairT d q) *
          weight natEulerTable quadInertPrimeSelector N (pairT d q)) ∈ theory M x :=
  weight_cover_le natEulerTable fun i _ h => copModOne_covered_by_split_and_inert i d q h

theorem copModOne_windowWeight_cover_le {M : PRAModel} {x : M.V} {N₀ N₁ : PTm 1} (d q : PTm 1)
    (cut : le N₀ N₁ ∈ theory M x) :
    le (windowWeight natEulerTable copModOnePrimeSelector N₀ N₁ (pairT d q) *
          windowDenominator natEulerTable N₀ N₁ (pairT d q))
       (windowWeight natEulerTable quadSplitPrimeSelector N₀ N₁ (pairT d q) *
          windowWeight natEulerTable quadInertPrimeSelector N₀ N₁ (pairT d q)) ∈ theory M x :=
  windowWeight_cover_le natEulerTable cut fun i _ _ h => copModOne_covered_by_split_and_inert i d q h

theorem twistedResidue_of_quadSplit {d q j : PTm n}
    (hg : Γ ⊢[PRAAx] gcd j d ≐ one) (hrb : Γ ⊢[PRAAx] rb d j ≐ one) :
    Γ ⊢[PRAAx] twistedResidue d q j ≐ zero := by
  unfold twistedResidue
  have hP : Γ ⊢[PRAAx] inst2 GRH.quadP j d ≐ one := by
    rw [GRH.inst2_quadP]
    exact (congrMul (eqb_of_eq hg) hrb).eqTrans (one_mul one)
  have hM : Γ ⊢[PRAAx] inst2 GRH.quadM j d ≐ zero := by
    rw [GRH.inst2_quadM]
    exact (congrMul (eqb_of_eq hg) ((congrMonus (.eqRefl one) hrb).eqTrans (monus_self one))).eqTrans (mul_zero one)
  exact (congrMul (.eqRefl _)
    (congrAdd ((congrMonus (.eqRefl one) hP).eqTrans (monus_self one)) hM)).eqTrans
    ((congrMul (.eqRefl _) (add_zero zero)).eqTrans (mul_zero _))

theorem twistedResidue_of_quadInert {d q j : PTm n}
    (hrem : Γ ⊢[PRAAx] rem j q ≐ rem one q)
    (hg : Γ ⊢[PRAAx] gcd j d ≐ one) (hrb : Γ ⊢[PRAAx] rb d j ≐ zero) :
    Γ ⊢[PRAAx] twistedResidue d q j ≐ two := by
  unfold twistedResidue
  have hP : Γ ⊢[PRAAx] inst2 GRH.quadP j d ≐ zero := by
    rw [GRH.inst2_quadP]
    exact (congrMul (eqb_of_eq hg) hrb).eqTrans (mul_zero one)
  have hM : Γ ⊢[PRAAx] inst2 GRH.quadM j d ≐ one := by
    rw [GRH.inst2_quadM]
    exact (congrMul (eqb_of_eq hg) ((congrMonus (.eqRefl one) hrb).eqTrans (monus_zero one))).eqTrans (one_mul one)
  exact (congrMul (eqb_of_eq hrem)
    (congrAdd ((congrMonus (.eqRefl one) hP).eqTrans (monus_zero one)) hM)).eqTrans one_mul_one_add_one_qt

private theorem factor_modOne_eq_copModOne_of_ne {M : PRAModel} {x : M.V} {i d q : PTm 1}
    (hd : prime d ∈ theory M x)
    (hne : neg (succ (succ i) ≐ d) ∈ theory M x) :
    (inst2 (WeightedSelection.factor natEulerTable modOnePrimeSelector) i q ≐
      inst2 (WeightedSelection.factor natEulerTable copModOnePrimeSelector) i (pairT d q)) ∈
      theory M x := by
  have hb1 : (inst2 (WeightedSelection.base natEulerTable) i q ≐ succ i) ∈ theory M x :=
    of_derivation .nil (base_natEulerTable_at i q)
  have hb2 : (inst2 (WeightedSelection.base natEulerTable) i (pairT d q) ≐ succ i) ∈ theory M x :=
    of_derivation .nil (base_natEulerTable_at i (pairT d q))
  simp only [WeightedSelection.factor, inst2, PTm.subst_add, subst_eqb, ConciseIPRA.PTm.subst_zero]
  by_cases hp : (isP (succ (succ i)) ≐ one) ∈ theory M x
  · have hcop : (gcd (succ (succ i)) d ≐ one) ∈ theory M x := by
      ipra_derive [hp, hd, hne]
      exact gcd_distinct_primes (prime_of_isP hp) hd hne
    have hsel_eq : (inst2 modOnePrimeSelector i q ≐
        inst2 copModOnePrimeSelector i (pairT d q)) ∈ theory M x := by
      rw [modOnePrimeSelector_at i q]
      ipra_derive [hcop]
      exact (congrMonus (.eqRefl one) ((Common.mul_one_right _).eqSymm.eqTrans
        (congrMul (.eqRefl _) (eqb_of_eq hcop).eqSymm))).eqTrans
        (copModOnePrimeSelector_at i d q).eqSymm
    ipra_derive [hb1, hb2, hsel_eq]
    exact congrAdd (hb1.eqTrans hb2.eqSymm) (Common.congrEqb hsel_eq (.eqRefl zero))
  · have hp0 : (isP (succ (succ i)) ≐ zero) ∈ theory M x :=
      (isP_cases_mem (M := M) (x := x) (succ (succ i))).resolve_right hp
    have hsel_eq : (inst2 modOnePrimeSelector i q ≐
        inst2 copModOnePrimeSelector i (pairT d q)) ∈ theory M x := by
      rw [modOnePrimeSelector_at i q]
      ipra_derive [hp0]
      exact (congrMonus (.eqRefl one) ((congrMul hp0 (.eqRefl _)).eqTrans (zero_mul _))).eqTrans
        ((copModOnePrimeSelector_at i d q).eqTrans
          (congrMonus (.eqRefl one)
            ((congrMul ((congrMul hp0 (.eqRefl _)).eqTrans (zero_mul _)) (.eqRefl _)).eqTrans (zero_mul _)))).eqSymm
    ipra_derive [hb1, hb2, hsel_eq]
    exact congrAdd (hb1.eqTrans hb2.eqSymm) (Common.congrEqb hsel_eq (.eqRefl zero))

private theorem modOne_weight_le_two_mul_copModOne_in_model {M : PRAModel} {x : M.V}
    {N₀ d q : PTm 1} (hd : prime d ∈ theory M x) :
    le (weight natEulerTable modOnePrimeSelector N₀ q)
       (two * weight natEulerTable copModOnePrimeSelector N₀ (pairT d q)) ∈ theory M x := by
  let i₀ := monus d two
  have hd_eq : (succ (succ i₀) ≐ d) ∈ theory M x := by
    ipra_derive [hd]; exact (prime_eq_succ_succ hd).eqSymm
  have hbase_le : ∀ k, le k i₀ ∈ theory M x →
      (weight natEulerTable modOnePrimeSelector k q ≐
        weight natEulerTable copModOnePrimeSelector k (pairT d q)) ∈ theory M x := by
    intro k hk
    by_contra hfail
    let badB : PTm 2 :=
      monus one
        (eqb (ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) (var 0) (Syn.subst ![var 1] q))
             (ap2 (prodF (WeightedSelection.factor natEulerTable copModOnePrimeSelector)) (var 0)
               (pairT (Syn.subst ![var 1] d) (Syn.subst ![var 1] q))))
    have hbad_at (u : PTm 1) : inst2 badB u (var 0) =
        monus one (eqb (weight natEulerTable modOnePrimeSelector u q)
                       (weight natEulerTable copModOnePrimeSelector u (pairT d q))) := by
      unfold badB weight inst2
      simp only [PTm.subst_monus, subst_eqb, subst_ap2, subst_pairT,
        PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
        Matrix.cons_val_zero, subst_lift2_qt]
    have hex : (BoundedReflection.exB badB (succ k) (var 0) ≐ one) ∈ theory M x := by
      ipra_derive [hne := mem_neg_iff.mpr hfail]
      refine BoundedReflection.ex_intro badB ?_ (le_refl (succ k))
      rw [hbad_at k]
      exact .impI (BoundedReflection.one_ne_zero _
        (((congrMonus (.eqRefl one) (eqb_of_ne hne.wk)).eqTrans (monus_zero one)).eqSymm.eqTrans Prf.hyp0))
    let w := BoundedReflection.wit badB (succ k) (var 0)
    have hw_spec : (lt w (succ k) ⋏ neg (inst2 badB w (var 0) ≐ zero)) ∈ theory M x := by
      ipra_derive [hex]; exact BoundedReflection.ex_elim badB hex
    have hw_lt := (mem_and_iff.mp hw_spec).1
    have hw_bad := (mem_and_iff.mp hw_spec).2
    rw [hbad_at w] at hw_bad
    have hw_ne : (weight natEulerTable modOnePrimeSelector w q ≐
        weight natEulerTable copModOnePrimeSelector w (pairT d q)) ∉ theory M x := by
      intro heq
      exact (show Fm.bot ∈ theory M x from by
        ipra_derive [hw_bad, heq]
        exact hw_bad.impE ((congrMonus (.eqRefl one) (eqb_of_eq heq)).eqTrans (monus_self one)))
    rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (zero_or_succ w)) with h0 | hs
    · exact hw_ne (by
        ipra_derive [h0]
        exact (congrAp2 _ h0 (.eqRefl q)).eqTrans
          ((prod_zero _ _).eqTrans ((prod_zero _ _).eqSymm.eqTrans (congrAp2 _ h0.eqSymm (.eqRefl _)))))
    · let w' := pred w
      have hw'_lt_w : lt w' w ∈ theory M x := by
        ipra_derive [hs]; exact le_congr (.eqRefl _) hs.eqSymm (le_refl (succ w'))
      have hmin : (inst2 badB w' (var 0) ≐ zero) ∈ theory M x := by
        ipra_derive [hw'_lt_w]; exact BoundedReflection.ex_least badB hw'_lt_w
      rw [hbad_at w'] at hmin
      have hw'_eq : (weight natEulerTable modOnePrimeSelector w' q ≐
          weight natEulerTable copModOnePrimeSelector w' (pairT d q)) ∈ theory M x := by
        ipra_derive [hmin]; exact eq_of_bit_eq hmin
      have hw'_ne_d : neg (succ (succ w') ≐ d) ∈ theory M x := by
        ipra_derive [hs, hw_lt, hk, hd_eq]
        refine .impI ?_
        exact le_lt_absurd _ (le_refl _)
          (le_congr (congrSucc (Prf.hyp0.eqTrans hd_eq.wk.eqSymm)) (.eqRefl _)
            (Order.succ_le_succ (Order.succ_le_succ
              (le_trans (le_congr hs.wk (.eqRefl k) (le_of_succ_le_succ_qt hw_lt.wk)) hk.wk))))
      have hfac := factor_modOne_eq_copModOne_of_ne (q := q) hd hw'_ne_d
      exact hw_ne (by
        ipra_derive [hs, hw'_eq, hfac]
        exact ((congrAp2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) hs (.eqRefl q)).eqTrans
            (prod_succ' (WeightedSelection.factor natEulerTable modOnePrimeSelector) w' q)).eqTrans
          ((congrMul hw'_eq hfac).eqTrans
            ((congrAp2 (prodF (WeightedSelection.factor natEulerTable copModOnePrimeSelector)) hs (.eqRefl (pairT d q))).eqTrans
              (prod_succ' (WeightedSelection.factor natEulerTable copModOnePrimeSelector) w' (pairT d q))).eqSymm))
  have hle_of_le_i₀ : ∀ k, le k i₀ ∈ theory M x →
      le (weight natEulerTable modOnePrimeSelector k q)
         (two * weight natEulerTable copModOnePrimeSelector k (pairT d q)) ∈ theory M x := by
    intro k hk
    have heq := hbase_le k hk
    ipra_derive [heq]
    exact le_congr heq.eqSymm (.eqRefl _)
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ Common.one_le_two))
  rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (lt_or_le i₀ N₀)) with hgt | hle
  · have hi₀_eq := hbase_le i₀ (of_derivation .nil (le_refl i₀))
    have hstep_i₀ : le (weight natEulerTable modOnePrimeSelector (succ i₀) q)
        (two * weight natEulerTable copModOnePrimeSelector (succ i₀) (pairT d q)) ∈ theory M x := by
      have hf1 : le (inst2 (WeightedSelection.factor natEulerTable modOnePrimeSelector) i₀ q)
          (succ (succ i₀)) ∈ theory M x := by
        ipra_derive []
        simp only [WeightedSelection.factor, inst2, PTm.subst_add, subst_eqb, ConciseIPRA.PTm.subst_zero]
        exact le_congr (congrAdd (base_natEulerTable_at i₀ q).eqSymm (.eqRefl _)) (.eqRefl _)
          (le_congr (.eqRefl _) (succ_eq_add_one (succ i₀)).eqSymm
            (add_le_add_left (succ i₀) (Common.eqb_le_one _ _)))
      have hf2 : (inst2 (WeightedSelection.factor natEulerTable copModOnePrimeSelector) i₀ (pairT d q) ≐
          succ i₀) ∈ theory M x := by
        have hncop : neg (gcd (succ (succ i₀)) d ≐ one) ∈ theory M x := by
          ipra_derive [hd, hd_eq]
          refine .impI ?_
          have hgg : _ ⊢[PRAAx] d ≐ one :=
            (Gcd.gcd_of_dvd (dvd_refl d)).eqSymm.eqTrans
              ((Gcd.congrGcd hd_eq.wk.eqSymm (.eqRefl d)).eqTrans Prf.hyp0)
          exact le_lt_absurd _ (le_congr (.eqRefl two) hgg hd.wk.andE₁) (le_refl two)
        ipra_derive [hncop]
        simp only [WeightedSelection.factor, inst2, PTm.subst_add, subst_eqb, ConciseIPRA.PTm.subst_zero]
        have hsel1 : _ ⊢[PRAAx] inst2 copModOnePrimeSelector i₀ (pairT d q) ≐ one :=
          (copModOnePrimeSelector_at i₀ d q).eqTrans
            ((congrMonus (.eqRefl one) ((congrMul (.eqRefl _) (eqb_of_ne hncop)).eqTrans (mul_zero _))).eqTrans
              (monus_zero one))
        exact (congrAdd (base_natEulerTable_at i₀ (pairT d q))
          ((Common.congrEqb hsel1 (.eqRefl zero)).eqTrans DiophantineNumberTheory.ResidueCharacter.eqb_one_zero)).eqTrans
          (add_zero _)
      ipra_derive [hi₀_eq, hf1, hf2, hd, hd_eq]
      have hpos_i₀ : _ ⊢[PRAAx] le one (succ i₀) :=
        le_of_succ_le_succ_qt (le_congr (.eqRefl two) hd_eq.eqSymm hd.andE₁)
      have h2le : _ ⊢[PRAAx] le (succ (succ i₀)) (two * succ i₀) :=
        le_congr (succ_eq_add_one (succ i₀)).eqSymm
          (by ipra_ring : _ ⊢[PRAAx] succ i₀ + succ i₀ ≐ two * succ i₀)
          (add_le_add_left (succ i₀) hpos_i₀)
      have hfac_le : _ ⊢[PRAAx] le (inst2 (WeightedSelection.factor natEulerTable modOnePrimeSelector) i₀ q)
          (two * inst2 (WeightedSelection.factor natEulerTable copModOnePrimeSelector) i₀ (pairT d q)) :=
        le_trans hf1 (le_congr (.eqRefl _) (congrMul (.eqRefl two) hf2.eqSymm) h2le)
      have hmul_le := Common.mul_le_mul (le_of_eq_qt hi₀_eq) hfac_le
      exact le_congr (prod_succ' _ i₀ q).eqSymm
        ((mul_assoc _ two _).eqSymm.eqTrans
          ((congrMul (mul_comm _ two) (.eqRefl _)).eqTrans
            ((mul_assoc two _ _).eqTrans
              (congrMul (.eqRefl two) (prod_succ' _ i₀ (pairT d q)).eqSymm))))
        hmul_le
    -- For all k ≥ succ i₀, factors agree so `≤ 2 * _` persists.
    by_contra hfail
    let D := monus N₀ (succ i₀)
    let badB : PTm 2 :=
      monus
        (ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector))
          (succ (Syn.subst ![var 1] i₀) + var 0) (Syn.subst ![var 1] q))
        (two * ap2 (prodF (WeightedSelection.factor natEulerTable copModOnePrimeSelector))
          (succ (Syn.subst ![var 1] i₀) + var 0) (pairT (Syn.subst ![var 1] d) (Syn.subst ![var 1] q)))
    have hbad_at (u : PTm 1) : inst2 badB u (var 0) =
        monus (weight natEulerTable modOnePrimeSelector (succ i₀ + u) q)
              (two * weight natEulerTable copModOnePrimeSelector (succ i₀ + u) (pairT d q)) := by
      unfold badB weight inst2
      simp only [PTm.subst_monus, PTm.subst_mul, PTm.subst_add, subst_ap2, subst_pairT,
        PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
        Matrix.cons_val_zero, subst_lift2_qt]
    have hD_eq : (succ i₀ + D ≐ N₀) ∈ theory M x := by
      ipra_derive [hgt]; exact add_monus_of_le_qt hgt
    have hex : (BoundedReflection.exB badB (succ D) (var 0) ≐ one) ∈ theory M x := by
      have hne_zero : (inst2 badB D (var 0) ≐ zero) ∉ theory M x := fun hz => hfail (by
        rw [hbad_at D] at hz
        ipra_derive [hD_eq, hz]
        exact le_congr (congrAp2 _ hD_eq (.eqRefl q)) (congrMul (.eqRefl two) (congrAp2 _ hD_eq (.eqRefl _))) hz)
      ipra_derive [hne := mem_neg_iff.mpr hne_zero]
      exact BoundedReflection.ex_intro badB hne (le_refl (succ D))
    let w := BoundedReflection.wit badB (succ D) (var 0)
    have hw_spec : (lt w (succ D) ⋏ neg (inst2 badB w (var 0) ≐ zero)) ∈ theory M x := by
      ipra_derive [hex]; exact BoundedReflection.ex_elim badB hex
    have hw_bad := (mem_and_iff.mp hw_spec).2
    have hw_fail : ¬ le (weight natEulerTable modOnePrimeSelector (succ i₀ + w) q)
        (two * weight natEulerTable copModOnePrimeSelector (succ i₀ + w) (pairT d q)) ∈ theory M x :=
      fun hl => (show Fm.bot ∈ theory M x from by
        rw [hbad_at w] at hw_bad
        ipra_derive [hw_bad, hl]; exact hw_bad.impE hl)
    rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (zero_or_succ w)) with h0 | hs
    · exact hw_fail (by
        ipra_derive [h0, hstep_i₀]
        have he := (congrAdd (.eqRefl (succ i₀)) h0).eqTrans (add_zero (succ i₀))
        exact le_congr (congrAp2 _ he.eqSymm (.eqRefl q))
          (congrMul (.eqRefl two) (congrAp2 _ he.eqSymm (.eqRefl _))) hstep_i₀)
    · let w' := pred w
      have hw'_lt_w : lt w' w ∈ theory M x := by
        ipra_derive [hs]; exact le_congr (.eqRefl _) hs.eqSymm (le_refl (succ w'))
      have hmin : (inst2 badB w' (var 0) ≐ zero) ∈ theory M x := by
        ipra_derive [hw'_lt_w]; exact BoundedReflection.ex_least badB hw'_lt_w
      rw [hbad_at w'] at hmin
      have hne_d : neg (succ (succ (succ i₀ + w')) ≐ d) ∈ theory M x := by
        ipra_derive [hd_eq]
        refine .impI ?_
        exact le_lt_absurd _ (le_congr (.eqRefl _) Prf.hyp0 (le_refl _))
          (le_congr (congrSucc hd_eq.wk) (.eqRefl _)
            (Order.succ_le_succ (Order.succ_le_succ (le_add_right (succ i₀) w'))))
      have hfac := factor_modOne_eq_copModOne_of_ne (q := q) hd hne_d
      exact hw_fail (by
        ipra_derive [hs, hmin, hfac]
        have hs' : [w ≐ succ (pred w),
            le (weight natEulerTable modOnePrimeSelector (succ i₀ + w') q)
               (two * weight natEulerTable copModOnePrimeSelector (succ i₀ + w') (pairT d q)),
            inst2 (WeightedSelection.factor natEulerTable modOnePrimeSelector) (succ i₀ + w') q ≐
              inst2 (WeightedSelection.factor natEulerTable copModOnePrimeSelector) (succ i₀ + w') (pairT d q)]
            ⊢[PRAAx] succ i₀ + w ≐ succ (succ i₀ + w') :=
          (congrAdd (.eqRefl _) hs).eqTrans (add_succ (succ i₀) w')
        exact le_congr ((congrAp2 _ hs' (.eqRefl q)).eqTrans (prod_succ' _ _ q)).eqSymm
          ((mul_assoc two _ _).eqTrans
            (congrMul (.eqRefl two) ((congrAp2 _ hs' (.eqRefl _)).eqTrans (prod_succ' _ _ _)).eqSymm))
          (Common.mul_le_mul hmin (le_of_eq_qt hfac)))
  · exact hle_of_le_i₀ N₀ hle

/-- Pure embedded iPRA comparison between `modOnePrimeSelector` and `copModOnePrimeSelector`. -/
theorem modOnePrime_weight_le_two_mul_copModOne {N₀ d q : PTm n}
    (hd : Γ ⊢[PRAAx] prime d) :
    Γ ⊢[PRAAx]
      le (ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) N₀ q)
         (two * ap2 (prodF (WeightedSelection.factor natEulerTable copModOnePrimeSelector)) N₀ (pairT d q)) := by
  let θ : Fm PTm 1 :=
    (isP (sndT (fstT (var 0))) ≐ one) ⟶
      le (ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector))
            (fstT (fstT (var 0))) (sndT (var 0)))
         (two * ap2 (prodF (WeightedSelection.factor natEulerTable copModOnePrimeSelector))
            (fstT (fstT (var 0))) (pairT (sndT (fstT (var 0))) (sndT (var 0))))
  have hclosed : ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all θ := by
    refine pra_of_models (.all (.qf ⟨trivial, trivial⟩)) fun M x => ?_
    have hx : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
    rw [hx]
    change θ ∈ theory M x
    unfold θ
    rw [mem_imp_iff]
    intro hpd
    exact modOne_weight_le_two_mul_copModOne_in_model (by ipra_derive [hpd]; exact prime_of_isP hpd)
  have h0 : Γ ⊢[PRAAx] θ.subst ![pairT (pairT N₀ d) q] :=
    inst (Γ := Γ) hclosed.allOpen ![pairT (pairT N₀ d) q]
  dsimp only [θ] at h0
  rw [Fm.subst_imp, subst_isP_eq_one_qt] at h0
  have h1 : Syn.subst ![pairT (pairT N₀ d) q] (sndT (fstT (var 0))) =
      sndT (fstT (pairT (pairT N₀ d) q)) := by
    simp only [subst_sndT, subst_fstT, Syn.subst_var, Matrix.cons_val_zero]
  have h2 : (le (ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector))
        (fstT (fstT (var 0))) (sndT (var 0)))
       (two * ap2 (prodF (WeightedSelection.factor natEulerTable copModOnePrimeSelector))
        (fstT (fstT (var 0))) (pairT (sndT (fstT (var 0))) (sndT (var 0))))).subst
        ![pairT (pairT N₀ d) q] =
      le (ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector))
        (fstT (fstT (pairT (pairT N₀ d) q))) (sndT (pairT (pairT N₀ d) q)))
       (two * ap2 (prodF (WeightedSelection.factor natEulerTable copModOnePrimeSelector))
        (fstT (fstT (pairT (pairT N₀ d) q)))
        (pairT (sndT (fstT (pairT (pairT N₀ d) q))) (sndT (pairT (pairT N₀ d) q)))) := by
    simp only [subst_le, subst_ap2, PTm.subst_mul, subst_pairT, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  rw [h1, h2] at h0
  have hfst := fst_pair (Γ := Γ) (pairT N₀ d) q
  have hq := snd_pair (Γ := Γ) (pairT N₀ d) q
  have hN := (congrFst hfst).eqTrans (fst_pair N₀ d)
  have hd_eq := (congrSnd hfst).eqTrans (snd_pair N₀ d)
  have hres := Prf.impE h0 (isP_of_prime (Valuation.prime_congr hd_eq.eqSymm hd))
  exact le_congr
    (congrAp2 _ hN hq)
    (congrMul (.eqRefl two) (congrAp2 _ hN (Common.congrPairT hd_eq hq)))
    hres

-- ============================================================================
-- Section 2: Balanced `(q * d)`-periodic action of rank `two * phi q`
-- ============================================================================

private theorem quadTwist_fiber_eq_half {M : PRAModel} {x : M.V}
    {act : PTm 3} {q d i j : PTm 1}
    (hq : le one q ∈ theory M x)
    (hd : prime d ∈ theory M x)
    (hodd : (par d ≐ one) ∈ theory M x)
    (hcop : (gcd q d ≐ one) ∈ theory M x)
    (hi : lt i (two * phi q) ∈ theory M x)
    (hj : lt j (two * phi q) ∈ theory M x)
    (hact_at : ∀ a k, inst3 act a k (var 0) =
      two * ReducedResidues.unitRank q (rem (a * ReducedResidues.label q (quo k two)) q) +
        bitXor (rb d a) (rem k two)) :
    (ap2 (sumF (copPeriodFiber act (q * d) i j)) (q * d) (var 0) ≐ half d) ∈ theory M x := by
  let M₀ := q * d
  have hq_pos : (q ≐ succ (pred q)) ∈ theory M x := by ipra_derive [hq]; exact Common.pos_of_one_le hq
  have hd2 : le two d ∈ theory M x := by ipra_derive [hd]; exact Mobius.prime_two hd
  have hd_pos : (d ≐ succ (pred d)) ∈ theory M x := by ipra_derive [hd]; exact prime_eq_succ_pred hd
  have hM₀_ge2 : le two M₀ ∈ theory M x := by
    ipra_derive [hq, hd2]
    exact le_congr (one_mul two) (.eqRefl M₀) (Common.mul_le_mul hq hd2)
  -- Shift the sum range from `1 ≤ c ≤ M₀` to `0 ≤ c < M₀` via `sum_shift_balance`.
  let fiber0 : PTm 2 :=
    eqb (gcd (var 0) (Syn.subst ![var 1] M₀)) one *
      eqb (inst3 act (var 0) (Syn.subst ![var 1] j) (var 1)) (Syn.subst ![var 1] i)
  have hfiber0_at (c : PTm 1) : inst2 fiber0 c (var 0) =
      eqb (gcd c M₀) one * eqb (inst3 act c j (var 0)) i := by
    simp only [fiber0, inst2, PTm.subst_mul, subst_eqb, Gcd.subst_gcd, subst_inst3,
      PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, subst_lift2_qt]
  have hshift_eq : (ap2 (sumF (copPeriodFiber act M₀ i j)) M₀ (var 0) ≐
      ap2 (sumF fiber0) M₀ (var 0)) ∈ theory M x := by
    have hsb_eq : (ap2 (sumF (copPeriodFiber act M₀ i j)) M₀ (var 0) ≐
        ap2 (sumF (shiftBody fiber0)) M₀ (var 0)) ∈ theory M x := by
      ipra_derive []
      refine sum_congr_bounded (copPeriodFiber act M₀ i j) (shiftBody fiber0) (var 0) (var 0) M₀
        (.allI (.impI ?_))
      have heq_tm :
          inst2 (copPeriodFiber act M₀ i j) (var 0 : PTm 2) (var 1 : PTm 2) =
            inst2 (shiftBody fiber0) (var 0 : PTm 2) (var 1 : PTm 2) := by
        rw [inst2_shiftBody]
        unfold copPeriodFiber fiber0 inst2
        simp only [PTm.subst_mul, subst_eqb, Gcd.subst_gcd, subst_inst3,
          PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one, subst_lift2_var1_qt]
      change (lt (var 0) (Syn.shift M₀) :: ([] : List (Fm PTm 1)).map Fm.shift) ⊢[PRAAx]
        inst2 (copPeriodFiber act M₀ i j) (var 0 : PTm 2) (var 1 : PTm 2) ≐
          inst2 (shiftBody fiber0) (var 0 : PTm 2) (var 1 : PTm 2)
      rw [heq_tm]
      exact .eqRefl _
    have hncop0 : neg (gcd zero M₀ ≐ one) ∈ theory M x := by
      ipra_derive [hM₀_ge2]
      refine .impI ?_
      exact le_lt_absurd _
        (le_congr (.eqRefl two)
          (((Gcd.gcd_comm zero M₀).eqTrans (Gcd.gcd_zero_right M₀)).eqSymm.eqTrans Prf.hyp0)
          hM₀_ge2.wk)
        (le_refl two)
    have hncopM : neg (gcd M₀ M₀ ≐ one) ∈ theory M x := by
      ipra_derive [hM₀_ge2]
      refine .impI ?_
      exact le_lt_absurd _
        (le_congr (.eqRefl two) ((Gcd.gcd_of_dvd (dvd_refl M₀)).eqSymm.eqTrans Prf.hyp0) hM₀_ge2.wk)
        (le_refl two)
    have hf0 : (inst2 fiber0 zero (var 0) ≐ zero) ∈ theory M x := by
      rw [hfiber0_at]; ipra_derive [hncop0]
      exact (congrMul (eqb_of_ne hncop0) (.eqRefl _)).eqTrans (zero_mul _)
    have hfM : (inst2 fiber0 M₀ (var 0) ≐ zero) ∈ theory M x := by
      rw [hfiber0_at]; ipra_derive [hncopM]
      exact (congrMul (eqb_of_ne hncopM) (.eqRefl _)).eqTrans (zero_mul _)
    ipra_derive [hsb_eq, hf0, hfM]
    exact hsb_eq.eqTrans
      (((add_zero _).eqSymm.eqTrans (congrAdd (.eqRefl _) hf0.eqSymm)).eqTrans
        ((sum_shift_balance fiber0 M₀ (var 0)).eqTrans
          ((congrAdd (.eqRefl _) hfM).eqTrans (add_zero _))))
  -- Unpack label coordinates `(i_q, i_b)` and `(j_q, j_b)`.
  let iq := quo i two
  let ib := rem i two
  let jq := quo j two
  let jb := rem j two
  have hiq_lt : lt iq (phi q) ∈ theory M x := by ipra_derive [hi]; exact quo_two_lt_of_lt hi
  have hjq_lt : lt jq (phi q) ∈ theory M x := by ipra_derive [hj]; exact quo_two_lt_of_lt hj
  have hi_eq : (i ≐ two * iq + ib) ∈ theory M x := by
    ipra_derive []; exact (div_mod_at (x := i) (Common.pos_of_one_le Common.one_le_two)).andE₁
  have hib_lt : lt ib two ∈ theory M x := by ipra_derive []; exact (div_mod_at (x := i) (Common.pos_of_one_le Common.one_le_two)).andE₂
  have hib_cases : (ib ≐ zero) ∈ theory M x ∨ (ib ≐ one) ∈ theory M x :=
    mem_or_iff.mp (of_derivation .nil (rem_two_cases i))
  have hjb_cases : (jb ≐ zero) ∈ theory M x ∨ (jb ≐ one) ∈ theory M x :=
    mem_or_iff.mp (of_derivation .nil (rem_two_cases j))
  -- Construct the unique residue `astar < q` solving `c * label q jq ≡ label q iq (mod q)`.
  let li := ReducedResidues.label q iq
  let lj := ReducedResidues.label q jq
  let invj := pw lj (pred (phi q))
  let astar := rem (invj * li) q
  have hli_lt : lt li q ∈ theory M x := by ipra_derive [hq, hiq_lt]; exact ReducedResidues.below q iq hiq_lt
  have hli_cop : (gcd q li ≐ one) ∈ theory M x := by
    ipra_derive [hq, hiq_lt]; exact ReducedResidues.unit_label q iq hq hiq_lt
  have hlj_cop : (gcd q lj ≐ one) ∈ theory M x := by
    ipra_derive [hq, hjq_lt]; exact ReducedResidues.unit_label q jq hq hjq_lt
  have hlj_cop_sym : (gcd lj q ≐ one) ∈ theory M x := by
    ipra_derive [hq_pos, hlj_cop]; exact CoprimeModulus.cop_symm hq_pos hlj_cop
  have hinv_spec : (rem (invj * lj) q ≐ rem one q) ∈ theory M x := by
    ipra_derive [hq, hlj_cop_sym]
    have hphi : _ ⊢[PRAAx] le one (phi q) := AnalyticNumberTheory.Order.phi_positive hq
    have hpow : _ ⊢[PRAAx] invj * lj ≐ pw lj (phi q) :=
      (pw_succ lj (pred (phi q))).eqSymm.eqTrans
        (congrAp2 powF (succ_pred_of_pos_qt hphi) (.eqRefl lj))
    exact (congrAp2 remF hpow (.eqRefl q)).eqTrans (Euler.euler_at hlj_cop_sym (Common.pos_of_one_le hq))
  have hastar_lt : lt astar q ∈ theory M x := by
    ipra_derive [hq_pos]; exact (div_mod_at (x := invj * li) hq_pos).andE₂
  -- Helper: `rem c q = astar` characterizes the mod-`q` part of `act c j = i` when `gcd c q = 1`.
  have hmodq_iff (c : PTm 1) (hcq : (gcd c q ≐ one) ∈ theory M x) :
      (ReducedResidues.unitRank q (rem (c * lj) q) ≐ iq) ∈ theory M x ↔
        (rem c q ≐ astar) ∈ theory M x := by
    constructor
    · intro hr
      ipra_derive [hq, hq_pos, hcq, hr, hlj_cop_sym, hinv_spec]
      have hinv_r : _ ⊢[PRAAx] rem (lj * invj) q ≐ rem one q :=
        (congrAp2 remF (mul_comm lj invj) (.eqRefl q)).eqTrans hinv_spec
      have hprod_cop : _ ⊢[PRAAx] gcd q (rem (c * lj) q) ≐ one :=
        (Gcd.congrGcd (.eqRefl q) (congrAp2 remF (mul_comm c lj) (.eqRefl q))).eqTrans
          (ModularArithmetic.unit_image q lj invj c hq hinv_r (Gcd.coprime_symm hcq))
      have hlab := (ReducedResidues.unit_rank q (rem (c * lj) q) hq
        (div_mod_at (x := c * lj) hq_pos).andE₂ hprod_cop).andE₂
      have hrem_li : _ ⊢[PRAAx] rem (c * lj) q ≐ li :=
        hlab.eqSymm.eqTrans (Foundations.SequenceComposition.entry_congr (.eqRefl _) hr)
      have hundo := ModularArithmetic.undo_unit_mod q lj invj c hq hinv_r
      exact hundo.eqSymm.eqTrans (congrAp2 remF (congrMul (.eqRefl invj)
        ((congrAp2 remF (mul_comm lj c) (.eqRefl q)).eqTrans hrem_li)) (.eqRefl q))
    · intro hrem_eq
      ipra_derive [hq, hq_pos, hrem_eq, hinv_spec, hli_lt, hiq_lt]
      have h1 := Foundations.ChineseRemainder.rem_mul_right_congr lj hq_pos hrem_eq
      have h3 := (congrAp2 remF
          ((congrMul (mul_comm invj li) (.eqRefl lj)).eqTrans (mul_assoc li invj lj))
          (.eqRefl q)).eqTrans
        ((Foundations.ChineseRemainder.rem_mul_congr_both hq_pos (.eqRefl (rem li q)) hinv_spec).eqTrans
          ((congrAp2 remF (Common.mul_one_right li) (.eqRefl q)).eqTrans
            (Division.div_mod_of_lt hq_pos hli_lt).andE₂))
      exact (rank_congr_qt Totient.totBody (h1.eqTrans h3) (.eqRefl q)).eqTrans
        (ReducedResidues.rank_label q iq hq hiq_lt)
  -- Helper matching `fiber0` against `GRH.twistB Q` for `same = true` (`quadP`) or `false` (`quadM`).
  have hmatch_sum (same : Bool) (Q : PTm 2)
      (hsame : if same then (ib ≐ jb) ∈ theory M x else (ib ≐ jb) ∉ theory M x)
      (hQ_at : ∀ c, (inst2 Q (rem c d) d ≐
          eqb (gcd (rem c d) d) one * (if same then rb d (rem c d) else monus one (rb d (rem c d)))) ∈ theory M x)
      (hsum_Q : (ap2 (sumF Q) d d ≐ half d) ∈ theory M x) :
      (ap2 (sumF fiber0) M₀ (var 0) ≐ half d) ∈ theory M x := by
    have hall : Fm.all (lt (var 0) (Syn.shift M₀) ⟶
        (inst2 fiber0 (var 0) (Syn.shift (var 0)) ≐
          inst2 (GRH.twistB Q) (var 0) (Syn.shift (pairT (pairT q d) (pairT astar d))))) ∈ theory M x := by
      refine (bounded_iff M x _ ?_ M₀).mpr ?_
      · exact trivial
      intro c _
      simp only [Fm.subst_eq, subst_inst2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      rw [hfiber0_at c, hact_at c j]
      have htw := of_derivation (M := M) (x := x) .nil (GRH.twistB_at Q c q d astar d)
      have hL_cases : (eqb (gcd c M₀) one *
            eqb (two * ReducedResidues.unitRank q (rem (c * lj) q) + bitXor (rb d c) jb) i ≐ zero) ∈ theory M x ∨
          (eqb (gcd c M₀) one *
            eqb (two * ReducedResidues.unitRank q (rem (c * lj) q) + bitXor (rb d c) jb) i ≐ one) ∈ theory M x := by
        rcases eqb_cases_mem (M := M) (x := x) (gcd c M₀) one with g0 | g1
        · left; ipra_derive [g0]; exact (congrMul g0 (.eqRefl _)).eqTrans (zero_mul _)
        · rcases eqb_cases_mem (M := M) (x := x)
              (two * ReducedResidues.unitRank q (rem (c * lj) q) + bitXor (rb d c) jb) i with r0 | r1
          · left; ipra_derive [r0]; exact (congrMul (.eqRefl _) r0).eqTrans (mul_zero _)
          · right; ipra_derive [g1, r1]; exact (congrMul g1 r1).eqTrans (one_mul one)
      have hQ_gcd : (eqb (gcd (rem c d) d) one ≐ eqb (gcd c d) one) ∈ theory M x := by
        ipra_derive [hd_pos]; exact Common.congrEqb (Gcd.gcd_rem c d) (.eqRefl one)
      have hQ_rb : (rb d (rem c d) ≐ rb d c) ∈ theory M x := by
        ipra_derive [hd_pos]; exact GRH.qc_rb_rem c hd_pos
      have hbit_pair_eq :
          (bitXor (rb d c) jb ≐ ib) ∈ theory M x ↔
            (if same then (rb d c ≐ one) ∈ theory M x else (rb d c ≐ zero) ∈ theory M x) := by
        cases same
        · simp only [Bool.false_eq_true, ite_false] at hsame ⊢
          constructor
          · intro hb
            rcases rb_cases_mem (M := M) (x := x) d c with b0 | b1
            · exact b0
            · exfalso
              exact hsame (by
                ipra_derive [hb, b1]
                exact hb.eqSymm.eqTrans
                  ((congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) b1) (.eqRefl jb))).eqTrans
                    (bitXor_one_left jb (rem_two_cases j))))
          · intro b0
            rcases hjb_cases with j0 | j1
            · rcases hib_cases with i0 | i1
              · exact False.elim (hsame (by ipra_derive [i0, j0]; exact i0.eqTrans j0.eqSymm))
              · ipra_derive [b0, j0, i1]
                exact (congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) b0) j0)).eqTrans
                  ((congrMonus (.eqRefl one) ((Common.congrEqb (monus_zero one) (.eqRefl zero)).eqTrans
                    DiophantineNumberTheory.ResidueCharacter.eqb_one_zero)).eqTrans
                    ((monus_zero one).eqTrans i1.eqSymm))
            · rcases hib_cases with i0 | i1
              · ipra_derive [b0, j1, i0]
                exact (congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) b0) j1)).eqTrans
                  ((congrMonus (.eqRefl one) ((Common.congrEqb (monus_zero one) (.eqRefl one)).eqTrans
                    (eqb_of_eq (.eqRefl one)))).eqTrans
                    ((monus_self one).eqTrans i0.eqSymm))
              · exact False.elim (hsame (by ipra_derive [i1, j1]; exact i1.eqTrans j1.eqSymm))
        · simp only [ite_true] at hsame ⊢
          constructor
          · intro hb
            rcases rb_cases_mem (M := M) (x := x) d c with b0 | b1
            · exfalso
              rcases hjb_cases with j0 | j1
              · exact (show Fm.bot ∈ theory M x from by
                  ipra_derive [hb, b0, j0, hsame]
                  have hval := (congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) b0) j0)).eqTrans
                    ((congrMonus (.eqRefl one) ((Common.congrEqb (monus_zero one) (.eqRefl zero)).eqTrans
                      DiophantineNumberTheory.ResidueCharacter.eqb_one_zero)).eqTrans (monus_zero one))
                  exact BoundedReflection.one_ne_zero _ (hval.eqSymm.eqTrans (hb.eqTrans (hsame.eqTrans j0))))
              · exact (show Fm.bot ∈ theory M x from by
                  ipra_derive [hb, b0, j1, hsame]
                  have hval := (congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) b0) j1)).eqTrans
                    ((congrMonus (.eqRefl one) ((Common.congrEqb (monus_zero one) (.eqRefl one)).eqTrans
                      (eqb_of_eq (.eqRefl one)))).eqTrans (monus_self one))
                  exact BoundedReflection.one_ne_zero _ ((j1.eqSymm.eqTrans hsame.eqSymm).eqTrans (hb.eqSymm.eqTrans hval)))
            · exact b1
          · intro b1
            ipra_derive [b1, hsame]
            exact (congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) b1) (.eqRefl jb))).eqTrans
              ((bitXor_one_left jb (rem_two_cases j)).eqTrans hsame.eqSymm)
      have hR_val : (inst2 (GRH.twistB Q) c (pairT (pairT q d) (pairT astar d)) ≐
          eqb (rem c q) astar *
            (eqb (gcd c d) one * (if same then rb d c else monus one (rb d c)))) ∈ theory M x := by
        have hQa := hQ_at c
        cases same
        · simp only [Bool.false_eq_true, ite_false] at hQa ⊢
          ipra_derive [htw, hQa, hQ_gcd, hQ_rb]
          exact htw.eqTrans (congrMul (.eqRefl _) (hQa.eqTrans (congrMul hQ_gcd (congrMonus (.eqRefl one) hQ_rb))))
        · simp only [ite_true] at hQa ⊢
          ipra_derive [htw, hQa, hQ_gcd, hQ_rb]
          exact htw.eqTrans (congrMul (.eqRefl _) (hQa.eqTrans (congrMul hQ_gcd hQ_rb)))
      have hR_bit_cases :
          ((if same then rb d c else monus one (rb d c)) ≐ zero) ∈ theory M x ∨
          ((if same then rb d c else monus one (rb d c)) ≐ one) ∈ theory M x := by
        cases same
        · simp only [Bool.false_eq_true, ite_false]
          rcases rb_cases_mem (M := M) (x := x) d c with b0 | b1
          · right; ipra_derive [b0]; exact (congrMonus (.eqRefl one) b0).eqTrans (monus_zero one)
          · left; ipra_derive [b1]; exact (congrMonus (.eqRefl one) b1).eqTrans (monus_self one)
        · simp only [ite_true]; exact rb_cases_mem d c
      have hR_gcd_bit : (eqb (gcd c d) one * (if same then rb d c else monus one (rb d c)) ≐ zero) ∈ theory M x ∨
          (eqb (gcd c d) one * (if same then rb d c else monus one (rb d c)) ≐ one) ∈ theory M x := by
        rcases eqb_cases_mem (M := M) (x := x) (gcd c d) one with g0 | g1
        · left; ipra_derive [g0]; exact (congrMul g0 (.eqRefl _)).eqTrans (zero_mul _)
        · rcases hR_bit_cases with b0 | b1
          · left; ipra_derive [b0]; exact (congrMul (.eqRefl _) b0).eqTrans (mul_zero _)
          · right; ipra_derive [g1, b1]; exact (congrMul g1 b1).eqTrans (one_mul one)
      have hR_cases : (inst2 (GRH.twistB Q) c (pairT (pairT q d) (pairT astar d)) ≐ zero) ∈ theory M x ∨
          (inst2 (GRH.twistB Q) c (pairT (pairT q d) (pairT astar d)) ≐ one) ∈ theory M x := by
        rcases eqb_cases_mem (M := M) (x := x) (rem c q) astar with r0 | r1
        · left; ipra_derive [hR_val, r0]
          exact hR_val.eqTrans ((congrMul r0 (.eqRefl _)).eqTrans (zero_mul _))
        · rcases hR_gcd_bit with k0 | k1
          · left; ipra_derive [hR_val, k0]
            exact hR_val.eqTrans ((congrMul (.eqRefl _) k0).eqTrans (mul_zero _))
          · right; ipra_derive [hR_val, r1, k1]
            exact hR_val.eqTrans ((congrMul r1 k1).eqTrans (one_mul one))
      have hL1_iff : (eqb (gcd c M₀) one *
            eqb (two * ReducedResidues.unitRank q (rem (c * lj) q) + bitXor (rb d c) jb) i ≐ one) ∈ theory M x ↔
          (gcd c q ≐ one) ∈ theory M x ∧
          (gcd c d ≐ one) ∈ theory M x ∧
          (rem c q ≐ astar) ∈ theory M x ∧
          (if same then (rb d c ≐ one) ∈ theory M x else (rb d c ≐ zero) ∈ theory M x) := by
        rw [mul_eq_one_iff_bits (eqb_cases_mem _ _) (eqb_cases_mem _ _),
          eqb_eq_one_iff_mem, eqb_eq_one_iff_mem]
        constructor
        · rintro ⟨hgc, hact_eq⟩
          have hcq : (gcd c q ≐ one) ∈ theory M x := by
            ipra_derive [hgc]
            exact coprime_mul_right_left_qt hgc
          have hcd : (gcd c d ≐ one) ∈ theory M x := by
            ipra_derive [hgc]
            exact coprime_mul_right_right_qt hgc
          have hpair : (two * ReducedResidues.unitRank q (rem (c * lj) q) + bitXor (rb d c) jb ≐
              two * iq + ib) ∈ theory M x := by
            ipra_derive [hact_eq, hi_eq]; exact hact_eq.eqTrans hi_eq
          have hr_eq : (ReducedResidues.unitRank q (rem (c * lj) q) ≐ iq) ∈ theory M x := by
            ipra_derive [hpair, hib_lt]
            exact (quo_two_pair _ (bitXor_lt_two (rb d c) jb)).eqSymm.eqTrans
              ((congrAp2 quoF hpair (.eqRefl two)).eqTrans (quo_two_pair iq hib_lt))
          have hb_eq : (bitXor (rb d c) jb ≐ ib) ∈ theory M x := by
            ipra_derive [hpair, hib_lt]
            exact (rem_two_pair _ (bitXor_lt_two (rb d c) jb)).eqSymm.eqTrans
              ((congrAp2 remF hpair (.eqRefl two)).eqTrans (rem_two_pair iq hib_lt))
          exact ⟨hcq, hcd, (hmodq_iff c hcq).mp hr_eq, hbit_pair_eq.mp hb_eq⟩
        · rintro ⟨hcq, hcd, hrem_eq, hb_cond⟩
          have hgc : (gcd c M₀ ≐ one) ∈ theory M x := by
            ipra_derive [hcq, hcd]
            exact Gcd.coprime_symm
              (DiophantineNumberTheory.Coprime.coprime_mul_left
                (Gcd.coprime_symm hcq) (Gcd.coprime_symm hcd))
          have hr_eq := (hmodq_iff c hcq).mpr hrem_eq
          have hb_eq := hbit_pair_eq.mpr hb_cond
          refine ⟨hgc, ?_⟩
          ipra_derive [hr_eq, hb_eq, hi_eq]
          exact (congrAdd (congrMul (.eqRefl two) hr_eq) hb_eq).eqTrans hi_eq.eqSymm
      have hR1_iff : (inst2 (GRH.twistB Q) c (pairT (pairT q d) (pairT astar d)) ≐ one) ∈ theory M x ↔
          (gcd c q ≐ one) ∈ theory M x ∧
          (gcd c d ≐ one) ∈ theory M x ∧
          (rem c q ≐ astar) ∈ theory M x ∧
          (if same then (rb d c ≐ one) ∈ theory M x else (rb d c ≐ zero) ∈ theory M x) := by
        have hval_iff : (inst2 (GRH.twistB Q) c (pairT (pairT q d) (pairT astar d)) ≐ one) ∈ theory M x ↔
            (eqb (rem c q) astar * (eqb (gcd c d) one *
              (if same then rb d c else monus one (rb d c))) ≐ one) ∈ theory M x :=
          ⟨fun h => by ipra_derive [hR_val, h]; exact hR_val.eqSymm.eqTrans h,
           fun h => by ipra_derive [hR_val, h]; exact hR_val.eqTrans h⟩
        rw [hval_iff, mul_eq_one_iff_bits (eqb_cases_mem _ _) hR_gcd_bit,
          mul_eq_one_iff_bits (eqb_cases_mem _ _) hR_bit_cases,
          eqb_eq_one_iff_mem, eqb_eq_one_iff_mem]
        constructor
        · rintro ⟨hrem_eq, hcd, hbit_val⟩
          have hcq : (gcd c q ≐ one) ∈ theory M x := by
            ipra_derive [hq_pos, hrem_eq, hli_cop, hinv_spec]
            have hinv_lj_cop : _ ⊢[PRAAx] gcd (invj * lj) q ≐ one :=
              (Gcd.gcd_rem (invj * lj) q).eqSymm.eqTrans
                ((Gcd.congrGcd hinv_spec (.eqRefl q)).eqTrans
                  ((Gcd.gcd_rem one q).eqTrans
                    (Gcd.coprime_of_one_add_mul (M := q) (u := zero)
                      ((congrAdd (.eqRefl one) (mul_zero q)).eqTrans (add_zero one)).eqSymm)))
            have hinv_cop : _ ⊢[PRAAx] gcd invj q ≐ one :=
              DiophantineNumberTheory.Coprime.coprime_factor_right
                ((Gcd.congrGcd (mul_comm lj invj) (.eqRefl q)).eqTrans hinv_lj_cop)
            have hprod_cop := DiophantineNumberTheory.Coprime.coprime_mul_left
              hinv_cop (Gcd.coprime_symm hli_cop)
            exact (Gcd.gcd_rem c q).eqSymm.eqTrans
              ((Gcd.congrGcd hrem_eq (.eqRefl q)).eqTrans
                ((Gcd.gcd_rem (invj * li) q).eqTrans hprod_cop))
          have hb_cond : if same then (rb d c ≐ one) ∈ theory M x else (rb d c ≐ zero) ∈ theory M x := by
            cases same
            · simp only [Bool.false_eq_true, ite_false] at hbit_val ⊢
              rcases rb_cases_mem (M := M) (x := x) d c with b0 | b1
              · exact b0
              · exfalso
                exact (show Fm.bot ∈ theory M x from by
                  ipra_derive [b1, hbit_val]
                  exact BoundedReflection.one_ne_zero _
                    (hbit_val.eqSymm.eqTrans ((congrMonus (.eqRefl one) b1).eqTrans (monus_self one))))
            · simp only [ite_true] at hbit_val ⊢; exact hbit_val
          exact ⟨hcq, hcd, hrem_eq, hb_cond⟩
        · rintro ⟨_, hcd, hrem_eq, hb_cond⟩
          refine ⟨hrem_eq, hcd, ?_⟩
          cases same
          · simp only [Bool.false_eq_true, ite_false] at hb_cond ⊢
            ipra_derive [hb_cond]
            exact (congrMonus (.eqRefl one) hb_cond).eqTrans (monus_zero one)
          · simp only [ite_true] at hb_cond ⊢; exact hb_cond
      rcases hL_cases with hl0 | hl1
      · rcases hR_cases with hr0 | hr1
        · ipra_derive [hl0, hr0]; exact hl0.eqTrans hr0.eqSymm
        · exfalso
          have hl1 := hL1_iff.mpr (hR1_iff.mp hr1)
          exact (show Fm.bot ∈ theory M x from by
            ipra_derive [hl0, hl1]; exact BoundedReflection.one_ne_zero _ (hl1.eqSymm.eqTrans hl0))
      · rcases hR_cases with hr0 | hr1
        · exfalso
          have hr1 := hR1_iff.mpr (hL1_iff.mp hl1)
          exact (show Fm.bot ∈ theory M x from by
            ipra_derive [hr0, hr1]; exact BoundedReflection.one_ne_zero _ (hr1.eqSymm.eqTrans hr0))
        · ipra_derive [hl1, hr1]; exact hl1.eqTrans hr1.eqSymm
    ipra_derive [hall, hq_pos, hd_pos, hcop, hastar_lt, hsum_Q]
    exact (sum_congr_bounded _ _ _ _ _ hall).eqTrans
      ((GRH.crt_fiber_sum Q d hq_pos hd_pos hcop hastar_lt).eqTrans hsum_Q)
  -- Dispatch to `quadP` (`ib = jb`) or `quadM` (`ib ≠ jb`).
  have hfiber_val : (ap2 (sumF fiber0) M₀ (var 0) ≐ half d) ∈ theory M x := by
    by_cases hij : (ib ≐ jb) ∈ theory M x
    · refine hmatch_sum true GRH.quadP (by simp [hij]) (fun c => ?_)
        (by ipra_derive [hd, hodd]; exact GRH.quad_orth_pos hd hodd)
      simp only [ite_true]
      rw [GRH.inst2_quadP]
      exact of_derivation .nil (.eqRefl _)
    · refine hmatch_sum false GRH.quadM (by simp [hij]) (fun c => ?_)
        (by ipra_derive [hd, hodd]; exact GRH.quad_orth_neg hd hodd)
      simp only [Bool.false_eq_true, ite_false]
      rw [GRH.inst2_quadM]
      exact of_derivation .nil (.eqRefl _)
  ipra_derive [hshift_eq, hfiber_val]
  exact hshift_eq.eqTrans hfiber_val

-- ============================================================================
-- Section 3: Unconditional `up_S` Mertens upper bound in pure embedded iPRA
-- ============================================================================

/-- Effective Mertens constant for primes `p ≡ 1 (mod q)` with `rb d p = 1` at `m = two * phi q`. -/
def quadTwistMertensConst (q d : PTm n) : PTm n :=
  coprimeMertensConst (q * d) (two * phi q)

theorem quadTwistMertensConst_ge_one {q d : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] prime d) :
    Γ ⊢[PRAAx] le one (quadTwistMertensConst q d) :=
  coprimeMertensConst_ge_one
    (Common.one_le_mul _ _ hq (le_trans Common.one_le_two hd.andE₁))
    (Common.one_le_mul _ _ Common.one_le_two (AnalyticNumberTheory.Order.phi_positive hq))

/-- Model-point `up_S` Mertens upper bound for primes `p ≡ 1 (mod q)` split in `ℚ(√d)` at `m = two * phi q`. -/
theorem quadSplitPrime_weight_upper_in_model {M : PRAModel} {x : M.V} {N₀ L q d : PTm 1}
    (hq : le one q ∈ theory M x)
    (hd : prime d ∈ theory M x)
    (hodd : (par d ≐ one) ∈ theory M x)
    (hcop : (gcd q d ≐ one) ∈ theory M x)
    (hL : le one L ∈ theory M x)
    (hN : le (two + N₀) (pw two L) ∈ theory M x) :
    le (pw (weight natEulerTable quadSplitPrimeSelector N₀ (pairT d q)) (two * phi q))
       (quadTwistMertensConst q d * L *
          pw (denominator natEulerTable N₀ (pairT d q)) (two * phi q)) ∈ theory M x := by
  let M₀ := q * d
  let r := two * phi q
  let act : PTm 3 :=
    two * ReducedResidues.unitRank (Syn.subst ![var 2] q)
        (rem (var 0 * ReducedResidues.label (Syn.subst ![var 2] q) (quo (var 1) two)) (Syn.subst ![var 2] q)) +
      bitXor (rb (Syn.subst ![var 2] d) (var 0)) (rem (var 1) two)
  let W : PTm 2 :=
    monus one
      (eqb (rem (succ (succ (copPrimeVal (var 0) (Syn.subst ![var 1] M₀)))) (Syn.subst ![var 1] q))
           (rem one (Syn.subst ![var 1] q)) *
        rb (Syn.subst ![var 1] d) (succ (succ (copPrimeVal (var 0) (Syn.subst ![var 1] M₀)))))
  have hact_at (a j : PTm 1) : inst3 act a j (var 0) =
      two * ReducedResidues.unitRank q (rem (a * ReducedResidues.label q (quo j two)) q) +
        bitXor (rb d a) (rem j two) := by
    change Syn.subst ![a, j, var 0] act = _
    unfold act
    rw [PTm.subst_add, PTm.subst_mul, subst_two_qt,
      ReducedResidues.subst_unitRank, rem, subst_ap2, PTm.subst_mul,
      ReducedResidues.subst_label, quo, subst_ap2, subst_two_qt,
      subst_bitXor_qt, subst_rb_qt, subst_ap2, subst_two_qt]
    simp only [Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, subst_lift3_qt]
  have hact_at2 (a b : PTm 2) : inst3 act a b (var 1) =
      two * ReducedResidues.unitRank (Syn.shift q)
          (rem (a * ReducedResidues.label (Syn.shift q) (quo b two)) (Syn.shift q)) +
        bitXor (rb (Syn.shift d) a) (rem b two) := by
    change Syn.subst ![a, b, var 1] act = _
    unfold act
    rw [PTm.subst_add, PTm.subst_mul, subst_two_qt,
      ReducedResidues.subst_unitRank, rem, subst_ap2, PTm.subst_mul,
      ReducedResidues.subst_label, quo, subst_ap2, subst_two_qt,
      subst_bitXor_qt, subst_rb_qt, subst_ap2, subst_two_qt]
    simp only [Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, subst_lift3_var1_qt]
  have hW_at (t : PTm 1) : inst2 W t (var 0) =
      monus one
        (eqb (rem (succ (succ (copPrimeVal t M₀))) q) (rem one q) *
          rb d (succ (succ (copPrimeVal t M₀)))) := by
    change Syn.subst ![t, var 0] W = _
    unfold W
    rw [PTm.subst_monus, PTm.subst_mul, subst_eqb, rem, subst_ap2, subst_ap2, subst_rb_qt]
    simp only [PTm.subst_succ, ConciseIPRA.PTm.subst_zero, subst_lift2_qt]
    rw [show Syn.subst ![t, var 0] (copPrimeVal (var 0) (Syn.subst ![var 1] M₀)) = copPrimeVal t M₀ from
      copPrimeTable_at M₀ t]
  have hq_pos : (q ≐ succ (pred q)) ∈ theory M x := by ipra_derive [hq]; exact Common.pos_of_one_le hq
  have hd2 : le two d ∈ theory M x := by ipra_derive [hd]; exact Mobius.prime_two hd
  have hd_pos : (d ≐ succ (pred d)) ∈ theory M x := by ipra_derive [hd]; exact prime_eq_succ_pred hd
  have hM₀_pos : le one M₀ ∈ theory M x := by
    ipra_derive [hq, hd2]; exact Common.one_le_mul _ _ hq (le_trans Common.one_le_two hd2)
  have hr_pos : le one r ∈ theory M x := by
    ipra_derive [hq]
    exact Common.one_le_mul _ _ Common.one_le_two (AnalyticNumberTheory.Order.phi_positive hq)
  have hsplit_cop : ∀ a, (gcd a M₀ ≐ one) ∈ theory M x →
      (gcd a q ≐ one) ∈ theory M x ∧ (gcd a d ≐ one) ∈ theory M x := by
    intro a ha
    exact ⟨by ipra_derive [ha]; exact coprime_mul_right_left_qt ha,
           by ipra_derive [ha]; exact coprime_mul_right_right_qt ha⟩
  have haction : periodicCoprimeAction M x act W M₀ r := by
    refine ⟨hM₀_pos, hr_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a j ha hj
      rw [hact_at]
      have haq := (hsplit_cop a ha).1
      ipra_derive [hq, hq_pos, haq, hj]
      have hjq := quo_two_lt_of_lt hj
      have hlj := ReducedResidues.unit_label q (quo j two) hq hjq
      have hcop_prod := DiophantineNumberTheory.Coprime.coprime_mul_left haq (CoprimeModulus.cop_symm hq_pos hlj)
      have hrem_cop : _ ⊢[PRAAx] gcd q (rem (a * ReducedResidues.label q (quo j two)) q) ≐ one :=
        Gcd.coprime_symm ((Gcd.gcd_rem (a * ReducedResidues.label q (quo j two)) q).eqTrans hcop_prod)
      have hrq := (ReducedResidues.unit_rank q (rem (a * ReducedResidues.label q (quo j two)) q) hq
        (div_mod_at (x := a * ReducedResidues.label q (quo j two)) hq_pos).andE₂ hrem_cop).andE₁
      exact two_mul_add_lt hrq (bitXor_lt_two (rb d a) (rem j two))
    · intro j hj
      rw [hact_at]
      ipra_derive [hq, hq_pos, hd2, hj]
      have hjq := quo_two_lt_of_lt hj
      have hrem : _ ⊢[PRAAx] rem (one * ReducedResidues.label q (quo j two)) q ≐
          ReducedResidues.label q (quo j two) :=
        (congrAp2 remF (one_mul _) (.eqRefl q)).eqTrans
          (Division.div_mod_of_lt hq_pos (ReducedResidues.below q (quo j two) hjq)).andE₂
      have hrq := (rank_congr_qt Totient.totBody hrem (.eqRefl q)).eqTrans
        (ReducedResidues.rank_label q (quo j two) hq hjq)
      have hbit := (congrMonus (.eqRefl one) (Common.congrEqb
        (congrMonus (.eqRefl one) (GRH.qc_rb_one hd2)) (.eqRefl (rem j two)))).eqTrans
        (bitXor_one_left (rem j two) (rem_two_cases j))
      exact (congrAdd (congrMul (.eqRefl two) hrq) hbit).eqTrans
        (div_mod_at (x := j) (Common.pos_of_one_le Common.one_le_two)).andE₁.eqSymm
    · intro j _
      rw [hact_at2, hact_at2]
      dsimp only [M₀]
      rw [shift_mul_qt q d]
      ipra_derive [hd_pos]
      refine .allI ?_
      have hd_s : [d ≐ succ (pred d)].map Fm.shift ⊢[PRAAx] Syn.shift d ≐ succ (pred (Syn.shift d)) :=
        by simpa only [Fm.shift, Syn.shift, Fm.subst_eq, PTm.subst_succ, PTm.subst_pred] using hd_pos.shift
      let L : PTm 2 := ReducedResidues.label (Syn.shift q) (quo (Syn.shift j) two)
      have hq_part : [d ≐ succ (pred d)].map Fm.shift ⊢[PRAAx]
          ReducedResidues.unitRank (Syn.shift q) (rem ((var 0 + Syn.shift q * Syn.shift d) * L) (Syn.shift q)) ≐
          ReducedResidues.unitRank (Syn.shift q) (rem (var 0 * L) (Syn.shift q)) :=
        rank_congr_qt Totient.totBody
          ((congrAp2 remF (add_mul (var 0) (Syn.shift q * Syn.shift d) L) (.eqRefl (Syn.shift q))).eqTrans
            (rem_add_of_dvd (var 0 * L) (dvd_of_multiple (mul_assoc (Syn.shift q) (Syn.shift d) L))))
          (.eqRefl (Syn.shift q))
      have hrb_part : [d ≐ succ (pred d)].map Fm.shift ⊢[PRAAx]
          rb (Syn.shift d) (var 0 + Syn.shift q * Syn.shift d) ≐ rb (Syn.shift d) (var 0) :=
        (GRH.qc_rb_rem (var 0 + Syn.shift q * Syn.shift d) hd_s).eqSymm.eqTrans
          ((congrRb_qt (.eqRefl (Syn.shift d))
            (rem_add_of_dvd (var 0) (dvd_of_multiple (mul_comm (Syn.shift q) (Syn.shift d))))).eqTrans
            (GRH.qc_rb_rem (var 0) hd_s))
      exact congrAdd (congrMul (.eqRefl two) hq_part)
        (congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) hrb_part) (.eqRefl _)))
    · intro a b j ha hb hj
      rw [hact_at, hact_at, hact_at]
      obtain ⟨haq, had⟩ := hsplit_cop a ha
      obtain ⟨hbq, hbd⟩ := hsplit_cop b hb
      ipra_derive [hq, hq_pos, hd, hodd, hd2, haq, had, hbq, hbd, hj]
      have hjq := quo_two_lt_of_lt hj
      have hlj := ReducedResidues.unit_label q (quo j two) hq hjq
      have hb_cop := DiophantineNumberTheory.Coprime.coprime_mul_left hbq (CoprimeModulus.cop_symm hq_pos hlj)
      have hb_rem_cop : _ ⊢[PRAAx] gcd q (rem (b * ReducedResidues.label q (quo j two)) q) ≐ one :=
        Gcd.coprime_symm ((Gcd.gcd_rem (b * ReducedResidues.label q (quo j two)) q).eqTrans hb_cop)
      have hlab := (ReducedResidues.unit_rank q (rem (b * ReducedResidues.label q (quo j two)) q) hq
        (div_mod_at (x := b * ReducedResidues.label q (quo j two)) hq_pos).andE₂ hb_rem_cop).andE₂
      have hq_eq := rank_congr_qt Totient.totBody
        ((congrAp2 remF (mul_assoc a b _) (.eqRefl q)).eqTrans
          ((Foundations.ChineseRemainder.rem_mul_congr_both hq_pos (.eqRefl (rem a q))
            (Division.rem_idempotent (x := b * ReducedResidues.label q (quo j two)) hq_pos).eqSymm).eqTrans
          ((congrAp2 remF (congrMul (.eqRefl a) hlab.eqSymm) (.eqRefl q)).eqTrans
          (congrAp2 remF (congrMul (.eqRefl a) (Foundations.SequenceComposition.entry_congr (.eqRefl _)
            (quo_two_pair (ReducedResidues.unitRank q (rem (b * ReducedResidues.label q (quo j two)) q))
              (bitXor_lt_two (rb d b) (rem j two))).eqSymm)) (.eqRefl q)))))
        (.eqRefl q)
      have ha_pos := AnalyticNumberTheory.Euler.pos_of_cop hd2 had
      have hb_pos := AnalyticNumberTheory.Euler.pos_of_cop hd2 hbd
      have hda := AnalyticNumberTheory.Euler.cop_comm hd2 had
      have hdb := AnalyticNumberTheory.Euler.cop_comm hd2 hbd
      have hrb_eq := DiophantineNumberTheory.ResidueCharacter.rb_mul hd hodd ha_pos hb_pos hda hdb
      have hbit_eq :=
        (congrMonus (.eqRefl one) (Common.congrEqb (congrMonus (.eqRefl one) hrb_eq) (.eqRefl _))).eqTrans
          ((bitXor_assoc (rb d a) (rb d b) (rem j two)
            (GRH.qc_rb_cases d a) (GRH.qc_rb_cases d b) (rem_two_cases j)).eqTrans
          (congrMonus (.eqRefl one) (Common.congrEqb (.eqRefl _)
            (rem_two_pair (ReducedResidues.unitRank q (rem (b * ReducedResidues.label q (quo j two)) q))
              (bitXor_lt_two (rb d b) (rem j two))).eqSymm)))
      exact congrAdd (congrMul (.eqRefl two) hq_eq) hbit_eq
    · intro t j hj hsel
      unfold selected at hsel
      rw [hW_at] at hsel
      rw [hact_at]
      ipra_derive [hq, hq_pos, hj, hsel]
      have hrem1 : [le one q, q ≐ succ (pred q), lt j r,
          monus one (eqb (rem (succ (succ (copPrimeVal t M₀))) q) (rem one q) *
            rb d (succ (succ (copPrimeVal t M₀)))) ≐ zero] ⊢[PRAAx]
          rem (succ (succ (copPrimeVal t M₀))) q ≐ rem one q :=
        Common.eq_of_eqb_ne (.impI (BoundedReflection.one_ne_zero _
          (((congrMonus (.eqRefl one) ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _))).eqTrans
            (monus_zero one)).eqSymm.eqTrans hsel.wk)))
      have hrb1 : [le one q, q ≐ succ (pred q), lt j r,
          monus one (eqb (rem (succ (succ (copPrimeVal t M₀))) q) (rem one q) *
            rb d (succ (succ (copPrimeVal t M₀)))) ≐ zero] ⊢[PRAAx]
          rb d (succ (succ (copPrimeVal t M₀))) ≐ one :=
        .orE (GRH.qc_rb_cases d (succ (succ (copPrimeVal t M₀))))
          (BoundedReflection.one_ne_zero _
            (((congrMonus (.eqRefl one) ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _))).eqTrans
              (monus_zero one)).eqSymm.eqTrans hsel.wk))
          Prf.hyp0
      have hjq := quo_two_lt_of_lt hj
      have hrem := (Foundations.ChineseRemainder.rem_mul_right_congr (ReducedResidues.label q (quo j two)) hq_pos hrem1).eqTrans
        ((congrAp2 remF (one_mul _) (.eqRefl q)).eqTrans
          (Division.div_mod_of_lt hq_pos (ReducedResidues.below q (quo j two) hjq)).andE₂)
      have hrq := (rank_congr_qt Totient.totBody hrem (.eqRefl q)).eqTrans
        (ReducedResidues.rank_label q (quo j two) hq hjq)
      have hbit := (congrMonus (.eqRefl one) (Common.congrEqb
        (congrMonus (.eqRefl one) hrb1) (.eqRefl (rem j two)))).eqTrans
        (bitXor_one_left (rem j two) (rem_two_cases j))
      exact (congrAdd (congrMul (.eqRefl two) hrq) hbit).eqTrans
        (div_mod_at (x := j) (Common.pos_of_one_le Common.one_le_two)).andE₁.eqSymm
    · intro i j hi hj
      have h1 := quadTwist_fiber_eq_half hq hd hodd hcop hi hj hact_at
      have h2 := quadTwist_fiber_eq_half hq hd hodd hcop hi
        (by ipra_derive [hr_pos]; exact hr_pos) hact_at
      ipra_derive [h1, h2]
      exact h1.eqTrans h2.eqSymm
  exact haction.weight_upper_on_natEulerTable hL hN (fun j _ => by
    rw [selected_quadSplitPrimeSelector_iff]
    unfold selected
    rw [hW_at]
    constructor
    · rintro ⟨hisP, hrem, hgd, hrb⟩
      have hgq : (gcd (succ (succ j)) q ≐ one) ∈ theory M x := by
        ipra_derive [hq_pos, hrem]
        exact (Gcd.gcd_rem (succ (succ j)) q).eqSymm.eqTrans
          ((Gcd.congrGcd hrem (.eqRefl q)).eqTrans
            ((Gcd.gcd_rem one q).eqTrans
              (Gcd.coprime_of_one_add_mul (M := q) (u := zero)
                ((congrAdd (.eqRefl one) (mul_zero q)).eqTrans (add_zero one)).eqSymm)))
      have hgM : (gcd (succ (succ j)) M₀ ≐ one) ∈ theory M x := by
        ipra_derive [hgq, hgd]
        exact Gcd.coprime_symm
          (DiophantineNumberTheory.Coprime.coprime_mul_left
            (Gcd.coprime_symm hgq) (Gcd.coprime_symm hgd))
      refine ⟨hisP, hgM, ?_⟩
      ipra_derive [hM₀_pos, hisP, hgM, hrem, hrb]
      have hval := copPrimeVal_of_coprime_prime_shift hM₀_pos (prime_of_isP hisP) hgM
      have hrem' := (congrAp2 remF (congrSucc (congrSucc hval)) (.eqRefl q)).eqTrans hrem
      have hrb' := (congrRb_qt (.eqRefl d) (congrSucc (congrSucc hval))).eqTrans hrb
      exact (congrMonus (.eqRefl one)
        ((congrMul (eqb_of_eq hrem') hrb').eqTrans (one_mul one))).eqTrans (monus_self one)
    · rintro ⟨hisP, hgM, hwt⟩
      obtain ⟨_, hgd⟩ := hsplit_cop (succ (succ j)) hgM
      refine ⟨hisP, ?_, hgd, ?_⟩
      · ipra_derive [hM₀_pos, hisP, hgM, hwt]
        have hval := copPrimeVal_of_coprime_prime_shift hM₀_pos (prime_of_isP hisP) hgM
        exact (congrAp2 remF (congrSucc (congrSucc hval)).eqSymm (.eqRefl q)).eqTrans
          (Common.eq_of_eqb_ne (.impI (BoundedReflection.one_ne_zero _
            (((congrMonus (.eqRefl one) ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _))).eqTrans
              (monus_zero one)).eqSymm.eqTrans hwt.wk))))
      · ipra_derive [hM₀_pos, hisP, hgM, hwt]
        have hval := copPrimeVal_of_coprime_prime_shift hM₀_pos (prime_of_isP hisP) hgM
        exact (congrRb_qt (.eqRefl d) (congrSucc (congrSucc hval)).eqSymm).eqTrans
          (.orE (GRH.qc_rb_cases d (succ (succ (copPrimeVal (FilteredEnumeration.rank copPrimePred j M₀) M₀))))
            (BoundedReflection.one_ne_zero _
              (((congrMonus (.eqRefl one) ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _))).eqTrans
                (monus_zero one)).eqSymm.eqTrans hwt.wk))
            Prf.hyp0))

private def quadSplitMertensQF : Fm PTm 1 :=
  let N₀ := fstT (fstT (var 0))
  let L  := sndT (fstT (var 0))
  let q  := fstT (sndT (var 0))
  let d  := sndT (sndT (var 0))
  le one q ⟶ (isP d ≐ one) ⟶ (par d ≐ one) ⟶ (gcd q d ≐ one) ⟶ le one L ⟶
    le (two + N₀) (pw two L) ⟶
    le (pw (ap2 (prodF (WeightedSelection.factor natEulerTable quadSplitPrimeSelector)) N₀ (pairT d q))
            (two * phi q))
       (quadTwistMertensConst q d * L *
          pw (ap2 (prodF (WeightedSelection.base natEulerTable)) N₀ (pairT d q)) (two * phi q))

private theorem quadSplitMertens_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all quadSplitMertensQF := by
  refine pra_of_models (.all (.qf ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)) fun M x => ?_
  have hx : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
  rw [hx]
  change quadSplitMertensQF ∈ theory M x
  unfold quadSplitMertensQF
  rw [mem_imp_iff, mem_imp_iff, mem_imp_iff, mem_imp_iff, mem_imp_iff, mem_imp_iff]
  intro hq hpd hodd hcop hL hN
  exact quadSplitPrime_weight_upper_in_model hq (by ipra_derive [hpd]; exact prime_of_isP hpd) hodd hcop hL hN

/-- **Unconditional `up_S` Mertens upper bound in pure embedded iPRA**:
for `1 ≤ q`, odd prime `d`, `gcd q d = 1`, `1 ≤ L`, and `2 + N₀ ≤ 2^L`,
`weight(Sel, N₀, ⟨d, q⟩)^{2 φ(q)} ≤ quadTwistMertensConst q d · L · denominator(N₀, ⟨d, q⟩)^{2 φ(q)}`. -/
theorem quadSplitPrime_weight_mertens_upper {N₀ L q d : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] prime d)
    (hodd : Γ ⊢[PRAAx] par d ≐ one) (hcop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hL : Γ ⊢[PRAAx] le one L) (hN : Γ ⊢[PRAAx] le (two + N₀) (pw two L)) :
    Γ ⊢[PRAAx]
      le (pw (ap2 (prodF (WeightedSelection.factor natEulerTable quadSplitPrimeSelector)) N₀ (pairT d q))
             (two * phi q))
         (quadTwistMertensConst q d * L *
            pw (ap2 (prodF (WeightedSelection.base natEulerTable)) N₀ (pairT d q)) (two * phi q)) := by
  let z := pairT (pairT N₀ L) (pairT q d)
  have h0 : Γ ⊢[PRAAx] quadSplitMertensQF.subst ![z] :=
    inst (Γ := Γ) quadSplitMertens_closed.allOpen ![z]
  have hsubst_pw : ∀ (b u : PTm 1),
      Syn.subst ![z] (pw b u) = pw (Syn.subst ![z] b) (Syn.subst ![z] u) := fun b u => by simp [pw]
  have hsubst_c : ∀ (u v : PTm 1),
      Syn.subst ![z] (quadTwistMertensConst u v) =
        quadTwistMertensConst (Syn.subst ![z] u) (Syn.subst ![z] v) := by
    intro u v
    simp [quadTwistMertensConst, coprimeMertensConst, coefficient, dyadicCost, pw, two, phi]
  dsimp only [quadSplitMertensQF] at h0
  rw [Fm.subst_imp, Fm.subst_imp, subst_isP_eq_one_qt] at h0
  have hd_sub : Syn.subst ![z] (sndT (sndT (var 0))) = sndT (sndT z) := by
    simp only [subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
  have hq_sub : (le one (fstT (sndT (var 0)))).subst ![z] = le one (fstT (sndT z)) := by
    simp only [subst_le, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
      PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  have hrest_sub :
      ((par (sndT (sndT (var 0))) ≐ one) ⟶
       (gcd (fstT (sndT (var 0))) (sndT (sndT (var 0))) ≐ one) ⟶
       le one (sndT (fstT (var 0))) ⟶
       le (two + fstT (fstT (var 0))) (pw two (sndT (fstT (var 0)))) ⟶
       le (pw (ap2 (prodF (WeightedSelection.factor natEulerTable quadSplitPrimeSelector))
               (fstT (fstT (var 0))) (pairT (sndT (sndT (var 0))) (fstT (sndT (var 0)))))
              (two * phi (fstT (sndT (var 0)))))
          (quadTwistMertensConst (fstT (sndT (var 0))) (sndT (sndT (var 0))) * sndT (fstT (var 0)) *
             pw (ap2 (prodF (WeightedSelection.base natEulerTable))
                 (fstT (fstT (var 0))) (pairT (sndT (sndT (var 0))) (fstT (sndT (var 0)))))
                (two * phi (fstT (sndT (var 0)))))).subst ![z] =
      ((par (sndT (sndT z)) ≐ one) ⟶
       (gcd (fstT (sndT z)) (sndT (sndT z)) ≐ one) ⟶
       le one (sndT (fstT z)) ⟶
       le (two + fstT (fstT z)) (pw two (sndT (fstT z))) ⟶
       le (pw (ap2 (prodF (WeightedSelection.factor natEulerTable quadSplitPrimeSelector))
               (fstT (fstT z)) (pairT (sndT (sndT z)) (fstT (sndT z))))
              (two * phi (fstT (sndT z))))
          (quadTwistMertensConst (fstT (sndT z)) (sndT (sndT z)) * sndT (fstT z) *
             pw (ap2 (prodF (WeightedSelection.base natEulerTable))
                 (fstT (fstT z)) (pairT (sndT (sndT z)) (fstT (sndT z))))
                (two * phi (fstT (sndT z))))) := by
    simp only [Fm.subst_imp, Fm.subst_eq, subst_le, subst_ap2, subst_ap1,
      PTm.subst_add, PTm.subst_mul, Gcd.subst_gcd, subst_pairT, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, hsubst_c, hsubst_pw,
      PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  rw [hd_sub, hq_sub, hrest_sub] at h0
  have hfl := fst_pair (Γ := Γ) (pairT N₀ L) (pairT q d)
  have hfr := snd_pair (Γ := Γ) (pairT N₀ L) (pairT q d)
  have hN₀ := (congrFst hfl).eqTrans (fst_pair N₀ L)
  have hL_eq := (congrSnd hfl).eqTrans (snd_pair N₀ L)
  have hq_eq := (congrFst hfr).eqTrans (fst_pair q d)
  have hd_eq := (congrSnd hfr).eqTrans (snd_pair q d)
  have hres := Prf.impE (Prf.impE (Prf.impE (Prf.impE (Prf.impE (Prf.impE h0
    (le_congr (.eqRefl one) hq_eq.eqSymm hq))
    (isP_of_prime (Valuation.prime_congr hd_eq.eqSymm hd)))
    ((congrAp1 parF hd_eq).eqTrans hodd))
    ((Gcd.congrGcd hq_eq hd_eq).eqTrans hcop))
    (le_congr (.eqRefl one) hL_eq.eqSymm hL))
    (le_congr (congrAdd (.eqRefl two) hN₀.eqSymm)
      (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) hL_eq.eqSymm) hN)
  have hphi_eq : Γ ⊢[PRAAx] phi (fstT (sndT z)) ≐ phi q :=
    congrAp2 (sumF Totient.totBody) hq_eq hq_eq
  have hr_eq := congrMul (.eqRefl two) hphi_eq
  have hM_eq := congrMul hq_eq hd_eq
  have hmc_eq : Γ ⊢[PRAAx]
      quadTwistMertensConst (fstT (sndT z)) (sndT (sndT z)) ≐
      quadTwistMertensConst q d := by
    unfold quadTwistMertensConst coprimeMertensConst coefficient dyadicCost
    exact congrMul (congrMul (congrMul (congrMul (.eqRefl two)
      (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) (congrMul (.eqRefl one) hr_eq)))
      (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) hr_eq)) (.eqRefl _))
      (Combinatorics.BinomialTheorem.congrPw
        (congrMul hr_eq (congrAdd (congrAdd (congrMul hM_eq hM_eq)
          (congrMul (.eqRefl two) (congrMul (.eqRefl one) hM_eq))) (.eqRefl _)))
        hr_eq)
  have hpair_dq := Common.congrPairT hd_eq hq_eq
  exact le_congr
    (Combinatorics.BinomialTheorem.congrPw
      (congrAp2 (prodF (WeightedSelection.factor natEulerTable quadSplitPrimeSelector)) hN₀ hpair_dq) hr_eq)
    (congrMul (congrMul hmc_eq hL_eq)
      (Combinatorics.BinomialTheorem.congrPw
        (congrAp2 (prodF (WeightedSelection.base natEulerTable)) hN₀ hpair_dq) hr_eq))
    hres

/-- Unconditional model-point `up_S` bound along `dyadicEulerSchedule`. -/
theorem quadSplitPrime_dyadicSchedule_up_S {D : PRAModel} {x : D.V} {E₀ k q d : PTm 1}
    (hq : le one q ∈ theory D x) (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x) (hcop : (gcd q d ≐ one) ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x) :
    le (pw (weight natEulerTable quadSplitPrimeSelector (inst2 dyadicEulerSchedule k E₀) (pairT d q)) (two * phi q))
       (quadTwistMertensConst q d * (E₀ + k) *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) (pairT d q)) (two * phi q))
       ∈ theory D x := by
  ipra_derive [hq, hd, hodd, hcop, hE₀]
  have hL : _ ⊢[PRAAx] le one (E₀ + k) :=
    le_trans (le_succ_self one) (le_trans hE₀ (le_add_right E₀ k))
  exact quadSplitPrime_weight_mertens_upper hq hd hodd hcop hL
    (le_congr (.eqRefl _) (two_add_dyadicEulerSchedule hE₀) (le_refl _))

/-- Unconditional model-point `up_S` bound along `geomEulerSchedule`. -/
theorem quadSplitPrime_geomSchedule_up_S {D : PRAModel} {x : D.V} {E₀ R k q d : PTm 1}
    (hq : le one q ∈ theory D x) (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x) (hcop : (gcd q d ≐ one) ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x) (hR : le two R ∈ theory D x) :
    le (pw (weight natEulerTable quadSplitPrimeSelector (inst2 geomEulerSchedule k (pairT E₀ R)) (pairT d q)) (two * phi q))
       (quadTwistMertensConst q d * (E₀ * pw R k) *
          pw (denominator natEulerTable (inst2 geomEulerSchedule k (pairT E₀ R)) (pairT d q)) (two * phi q))
       ∈ theory D x := by
  ipra_derive [hq, hd, hodd, hcop, hE₀, hR]
  have hL : _ ⊢[PRAAx] le one (E₀ * pw R k) :=
    Common.one_le_mul _ _ (le_trans (le_succ_self one) hE₀)
      (pw_one_le (le_trans (le_succ_self one) hR) k)
  exact quadSplitPrime_weight_mertens_upper hq hd hodd hcop hL
    (le_congr (.eqRefl _) (two_add_geomEulerSchedule hE₀ hR) (le_refl _))

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
