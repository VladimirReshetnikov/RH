import IPRADerivations.Foundations.KroneckerDegrees
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.DiophantineNumberTheory.ModularCertificate
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Foundations.DivisionBounds

/-!
# First-Nonlinear-Block Packed Addresses, Cyclotomic Extension Separation, and Split-Gap Bounds

Lightweight embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` file imports)
closing blueprint Changes 2 (`NetMajorant` half-unit separation & `Frontier.lean`) and 4
(`FourierFirstBlock`, `sections/rh_order.tex` lines 19, 183, 187; `sections/rh_field.tex` lines
20–31, 45–57):

1. **Section 1 — First-Nonlinear-Block Packed Address Formula & No-Carry Uniqueness**:
   - `wordBlock`, `wordLength`, `firstBlockPlainWord`, `firstBlockAddress`,
     `firstBlockCountBody`, `firstBlockCountSeq`.
   - `sum_eqb_delta`, `sum_eqb_pow_delta`.
   - `firstBlockCountSeq_at`, `firstBlockCountSeq_totalDegree`,
     `firstBlockCountSeq_substitutedExponent`, `firstBlockPlainWord_is_word`,
     `firstBlockPlainWord_lt_block`, `firstBlockPlainWord_digit`,
     `firstBlockPlainWord_no_carry_unique`, `firstBlockAddress_lt_wordLength`,
     `firstBlockAddress_div_rem`.

2. **Section 2 — First-Block Coefficient Lemma (`M_{u,v} ≡ a · l_u^p · l_v (mod p)`)**:
   - `freshman_add_mod`: `(x + y)^p ≡ x^p + y^p (mod p)` for prime `p`.
   - `firstBlockMultiplicity`, `firstBlockMultiplicity_mod_p`.
   - `first_block_coeff_mod_p`, `first_block_coeff_fermat_symm`,
     `first_block_rank_one_minor_mod_p`.

3. **Section 3 — Four-Site Asymmetric Extension Contraction vs Scalar Symmetry Obstruction**:
   - `fifthRootCoord`, `extensionCoordBody`, `extensionCoordSum`, `extensionCoordSum_eq_sumF`,
     `extensionFourCoord`, `extensionFourCell`, `fourCyclePartner`.
   - `extensionFourCoord_higher_zero`, `extensionFourCell_eq_partner`,
     `extensionFourCell_asymmetric`.
   - Lightweight `scalarFourCellBody`, `scalarFourCell`, `cube_rem_three`,
     `scalarFourCell_symm`, and `extension_vs_scalar_path_separation`.

4. **Section 4 — Embedded `Frontier.top_slot`, `Frontier.split_gap`, and Half-Unit `NetMajorant`**:
   - `frontier_top_slot`, `frontier_split_gap`, `half_unit_unsplit_accepts_split_rejects`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.FourierFirstBlockAndSplitGap

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word word_of_counts word_bound)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker
  (totalDegree substitutedExponent substituted_exponent_digit)
open private degreeBody degree_body_at exponentBody exponent_body_at from
  IPRADerivations.Foundations.KroneckerSubstitution
open LeanProofs.IPRA.Probability.ProductPower (dg)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (freshman fermat_at)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_eqb_local {k m : ℕ} (σ : Fin k → PTm m) (a b : PTm k) :
    Syn.subst σ (eqb a b) = eqb (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [eqb, PTm.subst_monus, PTm.subst_add, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]

private theorem subst_pw_local {k m : ℕ} (σ : Fin k → PTm m) (b e : PTm k) :
    Syn.subst σ (pw b e) = pw (Syn.subst σ b) (Syn.subst σ e) := by
  simp only [pw, subst_ap2]

private theorem subst_sg_local {k m : ℕ} (σ : Fin k → PTm m) (a : PTm k) :
    Syn.subst σ (sg a) = sg (Syn.subst σ a) := by
  simp only [sg, PTm.subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem rem_lt_local (x p : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (rem x p) p :=
  Foundations.DivisionBounds.rem_lt x p hp

private theorem rem_eq_self_of_lt {x p : PTm n} (hp : Γ ⊢[PRAAx] le one p)
    (hlt : Γ ⊢[PRAAx] lt x p) : Γ ⊢[PRAAx] rem x p ≐ x := by
  have hpos := Common.pos_of_one_le hp
  have hx : Γ ⊢[PRAAx] x ≐ p * zero + x :=
    ((congrAdd (mul_zero p) (.eqRefl x)).eqTrans (zero_add x)).eqSymm
  exact (div_mod_unique_at hpos hx hlt).andE₂

private theorem congrEqb {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] eqb a b ≐ eqb a' b' := by
  unfold eqb
  exact congrMonus (.eqRefl _) (congrAdd (congrMonus ha hb) (congrMonus hb ha))

private theorem congrPw {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] pw a b ≐ pw a' b' :=
  congrAp2 powF hb ha

private theorem sum_succ' (body : PTm 2) (y x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF body) (succ y) x ≐ ap2 (sumF body) y x + inst2 body y x :=
  sum_succ body y x

/-! ## Section 1: First-Nonlinear-Block Packed Address Formula & No-Carry Uniqueness -/

/-- Degree block size `B_d = (d + 1)^L`. -/
def wordBlock (d L : PTm n) : PTm n := pw (succ d) L

/-- Truncated degree-`d` word table length `N_d = (d + 1)^L · (d + 1)`. -/
def wordLength (d L : PTm n) : PTm n := wordBlock d L * succ d

/-- Plain word encoding the monomial `z_u^p z_v` in radix `d + 1`: `p (d + 1)^u + (d + 1)^v`. -/
def firstBlockPlainWord (p d u v : PTm n) : PTm n := p * pw (succ d) u + pw (succ d) v

/-- Full packed address `(p + 1) B_d + p (d + 1)^u + (d + 1)^v` of `z_u^p z_v` in block `p + 1`. -/
def firstBlockAddress (p d L u v : PTm n) : PTm n :=
  succ p * wordBlock d L + firstBlockPlainWord p d u v

/-- Body computing multiplicity `p · [k = u] + [k = v]` at index `k = var 0` and `var 1 = (p, (u, v))`. -/
def firstBlockCountBody : PTm 2 :=
  fstT (var 1) * eqb (var 0) (fstT (sndT (var 1))) + eqb (var 0) (sndT (sndT (var 1)))

/-- Sequence of length `L` storing the exponent vector of `z_u^p z_v` (including `u = v`). -/
def firstBlockCountSeq (p L u v : PTm n) : PTm n :=
  sequence firstBlockCountBody L (pairT p (pairT u v))

private def eqbDeltaBody : PTm 2 := eqb (var 0) (var 1)

private def eqbPowDeltaBody : PTm 2 := eqb (var 0) (fstT (var 1)) * pw (sndT (var 1)) (var 0)

/-- Kronecker-delta sum: for `u < L`, `∑_{k < L} [k = u] = 1`. -/
theorem sum_eqb_delta (L u : PTm n) (hu : Γ ⊢[PRAAx] lt u L) :
    Γ ⊢[PRAAx] ap2 (sumF eqbDeltaBody) L u ≐ one := by
  let P : Fm PTm (n + 1) :=
    ap2 (sumF eqbDeltaBody) (var 0) (Syn.shift u) ≐ eqb (monus (succ (Syn.shift u)) (var 0)) zero
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst L) := by
    refine qfIndUpTo L trivial ?_ ?_
    · simp only [P, Fm.subst_eq, subst_ap2, subst_eqb_local, PTm.subst_monus,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift]
      refine (sum_zero eqbDeltaBody u).eqTrans ?_
      exact (eqb_of_ne (.impI (succ_ne_zero ((monus_zero (succ u)).wk.eqSymm.eqTrans Prf.hyp0)))).eqSymm
    · simp only [P, Fm.subst_eq, subst_ap2, subst_eqb_local, PTm.subst_monus,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
        Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift L) :: P :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] ap2 (sumF eqbDeltaBody) (var 0) (Syn.shift u) ≐
          eqb (monus (succ (Syn.shift u)) (var 0)) zero := Prf.hyp1
      have hsucc := sum_succ' (Γ := Δ) eqbDeltaBody (var 0) (Syn.shift u)
      have hinst : inst2 eqbDeltaBody (var 0) (Syn.shift u) = eqb (var 0) (Syn.shift u) := by
        simp only [eqbDeltaBody, inst2, subst_eqb_local, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hinst] at hsucc
      refine .orE (lt_or_le (var 0) (Syn.shift u)) ?_ ?_
      · let Δ1 : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift u) :: Δ
        have hne : Δ1 ⊢[PRAAx] neg ((var 0 : PTm (n + 1)) ≐ Syn.shift u) :=
          Common.ne_of_lt Prf.hyp0
        have heq0 : Δ1 ⊢[PRAAx] eqb (var 0) (Syn.shift u) ≐ zero := eqb_of_ne hne
        have hpos1 : Δ1 ⊢[PRAAx] le one (monus (succ (Syn.shift u)) (var 0)) :=
          Common.one_le_monus_of_lt _ _ (Order.lt_succ_of_le (le_of_lt Prf.hyp0))
        have hpos2 : Δ1 ⊢[PRAAx] le one (monus (succ (Syn.shift u)) (succ (var 0))) :=
          Common.one_le_monus_of_lt _ _ (by ipra_le sl (Prf.hyp0 : Δ1 ⊢[PRAAx] lt (var 0) (Syn.shift u)))
        have hm1 : Δ1 ⊢[PRAAx] eqb (monus (succ (Syn.shift u)) (var 0)) zero ≐ zero :=
          eqb_of_ne (.impI (lt_zero_absurd _ (le_congr (.eqRefl one) Prf.hyp0 hpos1.wk)))
        have hm2 : Δ1 ⊢[PRAAx] eqb (monus (succ (Syn.shift u)) (succ (var 0))) zero ≐ zero :=
          eqb_of_ne (.impI (lt_zero_absurd _ (le_congr (.eqRefl one) Prf.hyp0 hpos2.wk)))
        exact hsucc.wk.eqTrans ((congrAdd (ih.wk.eqTrans hm1) heq0).eqTrans ((add_zero zero).eqTrans hm2.eqSymm))
      · refine .orE (lt_or_eq_of_le (Prf.hyp0 : (le (Syn.shift u) (var 0) :: Δ) ⊢[PRAAx] _)) ?_ ?_
        · let Δ2 : List (Fm PTm (n + 1)) := lt (Syn.shift u) (var 0) :: le (Syn.shift u) (var 0) :: Δ
          have hne : Δ2 ⊢[PRAAx] neg ((var 0 : PTm (n + 1)) ≐ Syn.shift u) :=
            Order.ne_symm (Common.ne_of_lt (Prf.hyp0 : Δ2 ⊢[PRAAx] _))
          have heq0 : Δ2 ⊢[PRAAx] eqb (var 0) (Syn.shift u) ≐ zero := eqb_of_ne hne
          have hm1 : Δ2 ⊢[PRAAx] monus (succ (Syn.shift u)) (var 0) ≐ zero :=
            (Prf.hyp0 : Δ2 ⊢[PRAAx] lt (Syn.shift u) (var 0))
          have hm2 : Δ2 ⊢[PRAAx] monus (succ (Syn.shift u)) (succ (var 0)) ≐ zero :=
            le_trans (Prf.hyp0 : Δ2 ⊢[PRAAx] lt (Syn.shift u) (var 0)) (le_succ_self _)
          exact hsucc.wk.wk.eqTrans ((congrAdd (ih.wk.wk.eqTrans (congrEqb hm1 (.eqRefl _))) heq0).eqTrans
            ((add_zero _).eqTrans (congrEqb hm2 (.eqRefl _)).eqSymm))
        · let Δ3 : List (Fm PTm (n + 1)) := (Syn.shift u ≐ var 0) :: le (Syn.shift u) (var 0) :: Δ
          have heq : Δ3 ⊢[PRAAx] (var 0 : PTm (n + 1)) ≐ Syn.shift u := (Prf.hyp0 : Δ3 ⊢[PRAAx] _).eqSymm
          have heq1 : Δ3 ⊢[PRAAx] eqb (var 0) (Syn.shift u) ≐ one := eqb_of_eq heq
          have hpos1 : Δ3 ⊢[PRAAx] le one (monus (succ (Syn.shift u)) (var 0)) :=
            Common.one_le_monus_of_lt _ _ (le_congr (.eqRefl _) (congrSucc heq) (le_refl _))
          have hm1 : Δ3 ⊢[PRAAx] eqb (monus (succ (Syn.shift u)) (var 0)) zero ≐ zero :=
            eqb_of_ne (.impI (lt_zero_absurd _ (le_congr (.eqRefl one) Prf.hyp0 hpos1.wk)))
          have hm2 : Δ3 ⊢[PRAAx] eqb (monus (succ (Syn.shift u)) (succ (var 0))) zero ≐ one :=
            eqb_of_eq ((congrMonus (.eqRefl _) (congrSucc heq)).eqTrans (monus_self _))
          exact hsucc.wk.wk.eqTrans ((congrAdd (ih.wk.wk.eqTrans hm1) heq1).eqTrans
            ((zero_add one).eqTrans hm2.eqSymm))
  simp only [P, Fm.subst_eq, subst_ap2, subst_eqb_local, PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] at main
  exact main.eqTrans (eqb_of_eq hu)

/-- Weighted Kronecker-delta sum: for `u < L`, `∑_{k < L} [k = u] · b^k = b^u`. -/
theorem sum_eqb_pow_delta (L b u : PTm n) (hu : Γ ⊢[PRAAx] lt u L) :
    Γ ⊢[PRAAx] ap2 (sumF eqbPowDeltaBody) L (pairT u b) ≐ pw b u := by
  let P : Fm PTm (n + 1) :=
    ap2 (sumF eqbPowDeltaBody) (var 0) (pairT (Syn.shift u) (Syn.shift b)) ≐
      eqb (monus (succ (Syn.shift u)) (var 0)) zero * pw (Syn.shift b) (Syn.shift u)
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst L) := by
    refine qfIndUpTo L trivial ?_ ?_
    · simp only [P, Fm.subst_eq, subst_ap2, subst_pairT, PTm.subst_mul, subst_eqb_local,
        PTm.subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      have h0 := eqb_of_ne (Γ := Γ) (.impI (succ_ne_zero ((monus_zero (succ u)).wk.eqSymm.eqTrans Prf.hyp0)))
      exact (sum_zero eqbPowDeltaBody (pairT u b)).eqTrans
        (((congrMul h0 (.eqRefl _)).eqTrans (zero_mul _)).eqSymm)
    · simp only [P, Fm.subst_eq, subst_ap2, subst_pairT, PTm.subst_mul, subst_eqb_local,
        PTm.subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift L) :: P :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx]
          ap2 (sumF eqbPowDeltaBody) (var 0) (pairT (Syn.shift u) (Syn.shift b)) ≐
            eqb (monus (succ (Syn.shift u)) (var 0)) zero * pw (Syn.shift b) (Syn.shift u) := Prf.hyp1
      have hsucc := sum_succ' (Γ := Δ) eqbPowDeltaBody (var 0) (pairT (Syn.shift u) (Syn.shift b))
      have hinst : Δ ⊢[PRAAx]
          inst2 eqbPowDeltaBody (var 0) (pairT (Syn.shift u) (Syn.shift b)) ≐
            eqb (var 0) (Syn.shift u) * pw (Syn.shift b) (var 0) := by
        simp only [eqbPowDeltaBody, inst2, PTm.subst_mul, subst_eqb_local, subst_pw_local,
          subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact congrMul (congrEqb (.eqRefl _) (fst_pair _ _)) (congrPw (snd_pair _ _) (.eqRefl _))
      have hs := hsucc.eqTrans (congrAdd (.eqRefl _) hinst)
      refine .orE (lt_or_le (var 0) (Syn.shift u)) ?_ ?_
      · let Δ1 : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift u) :: Δ
        have hne : Δ1 ⊢[PRAAx] neg ((var 0 : PTm (n + 1)) ≐ Syn.shift u) := Common.ne_of_lt Prf.hyp0
        have heq0 : Δ1 ⊢[PRAAx] eqb (var 0) (Syn.shift u) ≐ zero := eqb_of_ne hne
        have hpos1 : Δ1 ⊢[PRAAx] le one (monus (succ (Syn.shift u)) (var 0)) :=
          Common.one_le_monus_of_lt _ _ (Order.lt_succ_of_le (le_of_lt Prf.hyp0))
        have hpos2 : Δ1 ⊢[PRAAx] le one (monus (succ (Syn.shift u)) (succ (var 0))) :=
          Common.one_le_monus_of_lt _ _ (by ipra_le sl (Prf.hyp0 : Δ1 ⊢[PRAAx] lt (var 0) (Syn.shift u)))
        have hm1 : Δ1 ⊢[PRAAx] eqb (monus (succ (Syn.shift u)) (var 0)) zero ≐ zero :=
          eqb_of_ne (.impI (lt_zero_absurd _ (le_congr (.eqRefl one) Prf.hyp0 hpos1.wk)))
        have hm2 : Δ1 ⊢[PRAAx] eqb (monus (succ (Syn.shift u)) (succ (var 0))) zero ≐ zero :=
          eqb_of_ne (.impI (lt_zero_absurd _ (le_congr (.eqRefl one) Prf.hyp0 hpos2.wk)))
        exact hs.wk.eqTrans ((congrAdd
          (ih.wk.eqTrans ((congrMul hm1 (.eqRefl _)).eqTrans (zero_mul _)))
          ((congrMul heq0 (.eqRefl _)).eqTrans (zero_mul _))).eqTrans
          ((add_zero zero).eqTrans ((congrMul hm2 (.eqRefl _)).eqTrans (zero_mul _)).eqSymm))
      · refine .orE (lt_or_eq_of_le (Prf.hyp0 : (le (Syn.shift u) (var 0) :: Δ) ⊢[PRAAx] _)) ?_ ?_
        · let Δ2 : List (Fm PTm (n + 1)) := lt (Syn.shift u) (var 0) :: le (Syn.shift u) (var 0) :: Δ
          have hne : Δ2 ⊢[PRAAx] neg ((var 0 : PTm (n + 1)) ≐ Syn.shift u) :=
            Order.ne_symm (Common.ne_of_lt (Prf.hyp0 : Δ2 ⊢[PRAAx] _))
          have heq0 : Δ2 ⊢[PRAAx] eqb (var 0) (Syn.shift u) ≐ zero := eqb_of_ne hne
          have hm1 : Δ2 ⊢[PRAAx] monus (succ (Syn.shift u)) (var 0) ≐ zero :=
            (Prf.hyp0 : Δ2 ⊢[PRAAx] lt (Syn.shift u) (var 0))
          have hm2 : Δ2 ⊢[PRAAx] monus (succ (Syn.shift u)) (succ (var 0)) ≐ zero :=
            le_trans (Prf.hyp0 : Δ2 ⊢[PRAAx] lt (Syn.shift u) (var 0)) (le_succ_self _)
          exact hs.wk.wk.eqTrans ((congrAdd
            (ih.wk.wk.eqTrans (congrMul (congrEqb hm1 (.eqRefl _)) (.eqRefl _)))
            ((congrMul heq0 (.eqRefl _)).eqTrans (zero_mul _))).eqTrans
            ((add_zero _).eqTrans (congrMul (congrEqb hm2 (.eqRefl _)) (.eqRefl _)).eqSymm))
        · let Δ3 : List (Fm PTm (n + 1)) := (Syn.shift u ≐ var 0) :: le (Syn.shift u) (var 0) :: Δ
          have heq : Δ3 ⊢[PRAAx] (var 0 : PTm (n + 1)) ≐ Syn.shift u := (Prf.hyp0 : Δ3 ⊢[PRAAx] _).eqSymm
          have heq1 : Δ3 ⊢[PRAAx] eqb (var 0) (Syn.shift u) ≐ one := eqb_of_eq heq
          have hpos1 : Δ3 ⊢[PRAAx] le one (monus (succ (Syn.shift u)) (var 0)) :=
            Common.one_le_monus_of_lt _ _ (le_congr (.eqRefl _) (congrSucc heq) (le_refl _))
          have hm1 : Δ3 ⊢[PRAAx] eqb (monus (succ (Syn.shift u)) (var 0)) zero ≐ zero :=
            eqb_of_ne (.impI (lt_zero_absurd _ (le_congr (.eqRefl one) Prf.hyp0 hpos1.wk)))
          have hm2 : Δ3 ⊢[PRAAx] eqb (monus (succ (Syn.shift u)) (succ (var 0))) zero ≐ one :=
            eqb_of_eq ((congrMonus (.eqRefl _) (congrSucc heq)).eqTrans (monus_self _))
          exact hs.wk.wk.eqTrans ((congrAdd
            (ih.wk.wk.eqTrans ((congrMul hm1 (.eqRefl _)).eqTrans (zero_mul _)))
            ((congrMul heq1 (congrPw (.eqRefl _) heq)).eqTrans (one_mul _))).eqTrans
            ((zero_add _).eqTrans ((congrMul hm2 (.eqRefl _)).eqTrans (one_mul _)).eqSymm))
  simp only [P, Fm.subst_eq, subst_ap2, subst_pairT, PTm.subst_mul, subst_eqb_local,
    PTm.subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at main
  exact main.eqTrans ((congrMul (eqb_of_eq hu) (.eqRefl _)).eqTrans (one_mul _))

/-- Entry reading of `firstBlockCountSeq`: multiplicity at `k < L` is `p · [k = u] + [k = v]`. -/
theorem firstBlockCountSeq_at (p L u v k : PTm n) (hk : Γ ⊢[PRAAx] lt k L) :
    Γ ⊢[PRAAx] entry (firstBlockCountSeq p L u v) k ≐ p * eqb k u + eqb k v := by
  refine (sequence_decode firstBlockCountBody hk).eqTrans ?_
  have hp := fst_pair (Γ := Γ) p (pairT u v)
  have hu := (snd_pair (Γ := Γ) p (pairT u v)).fstE
  have hv := (snd_pair (Γ := Γ) p (pairT u v)).sndE
  simp only [firstBlockCountBody, inst2, PTm.subst_add, PTm.subst_mul, subst_eqb_local,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAdd (congrMul hp (congrEqb (.eqRefl k) hu)) (congrEqb (.eqRefl k) hv)

/-- Total degree of `firstBlockCountSeq p L u v` is `p + 1` (both `u ≠ v` and `u = v`). -/
theorem firstBlockCountSeq_totalDegree (p L u v : PTm n)
    (hu : Γ ⊢[PRAAx] lt u L) (hv : Γ ⊢[PRAAx] lt v L) :
    Γ ⊢[PRAAx] totalDegree (firstBlockCountSeq p L u v) L ≐ succ p := by
  have h1 : Γ ⊢[PRAAx] totalDegree (firstBlockCountSeq p L u v) L ≐
      p * ap2 (sumF eqbDeltaBody) L u + ap2 (sumF eqbDeltaBody) L v := by
    let A := firstBlockCountSeq p L u v
    let P : Fm PTm (n + 1) :=
      ap2 (sumF degreeBody) (var 0) (Syn.shift A) ≐
      Syn.shift p * ap2 (sumF eqbDeltaBody) (var 0) (Syn.shift u) +
        ap2 (sumF eqbDeltaBody) (var 0) (Syn.shift v)
    have main : Γ ⊢[PRAAx] P.subst (Syn.inst L) := by
      refine qfIndUpTo L trivial ?_ ?_
      · simp only [P, Fm.subst_eq, PTm.subst_add, PTm.subst_mul, subst_ap2,
          Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
        exact (sum_zero _ _).eqTrans
          ((congrAdd ((congrMul (.eqRefl p) (sum_zero _ u)).eqTrans (mul_zero p))
            (sum_zero _ v)).eqTrans (add_zero zero)).eqSymm
      · simp only [P, Fm.subst_eq, PTm.subst_add, PTm.subst_mul, subst_ap2,
          Syn.subst_var, Syn.repl_zero, subst_repl_shift]
        refine .impI ?_
        let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift L) :: P :: Γ.map Fm.shift
        have ih : Δ ⊢[PRAAx]
            ap2 (sumF degreeBody) (var 0) (Syn.shift A) ≐
            Syn.shift p * ap2 (sumF eqbDeltaBody) (var 0) (Syn.shift u) +
              ap2 (sumF eqbDeltaBody) (var 0) (Syn.shift v) := Prf.hyp1
        have hstep := sum_succ' (Γ := Δ) degreeBody (var 0) (Syn.shift A)
        rw [degree_body_at] at hstep
        have hA_eq : Syn.shift A =
            firstBlockCountSeq (Syn.shift p) (Syn.shift L) (Syn.shift u) (Syn.shift v) := by
          simp only [A, firstBlockCountSeq, Syn.shift, subst_sequence, subst_pairT]
        have hent : Δ ⊢[PRAAx] entry (Syn.shift A) (var 0) ≐
            Syn.shift p * eqb (var 0) (Syn.shift u) + eqb (var 0) (Syn.shift v) := by
          rw [hA_eq]
          exact firstBlockCountSeq_at _ _ _ _ _ Prf.hyp0
        have hsu := sum_succ' (Γ := Δ) eqbDeltaBody (var 0) (Syn.shift u)
        have hsv := sum_succ' (Γ := Δ) eqbDeltaBody (var 0) (Syn.shift v)
        have hiu : inst2 eqbDeltaBody (var 0) (Syn.shift u) = eqb (var 0) (Syn.shift u) := by
          simp only [eqbDeltaBody, inst2, subst_eqb_local, Syn.subst_var,
            Matrix.cons_val_zero, Matrix.cons_val_one]
        have hiv : inst2 eqbDeltaBody (var 0) (Syn.shift v) = eqb (var 0) (Syn.shift v) := by
          simp only [eqbDeltaBody, inst2, subst_eqb_local, Syn.subst_var,
            Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hiu] at hsu; rw [hiv] at hsv
        have hL := hstep.eqTrans (congrAdd ih hent)
        have hR := congrAdd (congrMul (.eqRefl (Syn.shift p)) hsu) hsv
        have hmid : Δ ⊢[PRAAx]
            (Syn.shift p * ap2 (sumF eqbDeltaBody) (var 0) (Syn.shift u) +
              ap2 (sumF eqbDeltaBody) (var 0) (Syn.shift v)) +
            (Syn.shift p * eqb (var 0) (Syn.shift u) + eqb (var 0) (Syn.shift v)) ≐
            Syn.shift p * (ap2 (sumF eqbDeltaBody) (var 0) (Syn.shift u) + eqb (var 0) (Syn.shift u)) +
            (ap2 (sumF eqbDeltaBody) (var 0) (Syn.shift v) + eqb (var 0) (Syn.shift v)) := by
          ipra_ring
        exact hL.eqTrans (hmid.eqTrans hR.eqSymm)
    simpa only [P, A, totalDegree, Fm.subst_eq, PTm.subst_add, PTm.subst_mul, subst_ap2,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main
  exact h1.eqTrans ((congrAdd ((congrMul (.eqRefl p) (sum_eqb_delta L u hu)).eqTrans
    (Common.mul_one_right p)) (sum_eqb_delta L v hv)).eqTrans
    ((add_succ p zero).eqTrans (congrSucc (add_zero p))))

/-- Substituted Kronecker exponent of `firstBlockCountSeq` equals `firstBlockPlainWord`. -/
theorem firstBlockCountSeq_substitutedExponent (p d L u v : PTm n)
    (hu : Γ ⊢[PRAAx] lt u L) (hv : Γ ⊢[PRAAx] lt v L) :
    Γ ⊢[PRAAx] substitutedExponent (firstBlockCountSeq p L u v) (succ d) L ≐
      firstBlockPlainWord p d u v := by
  have h1 : Γ ⊢[PRAAx] substitutedExponent (firstBlockCountSeq p L u v) (succ d) L ≐
      p * ap2 (sumF eqbPowDeltaBody) L (pairT u (succ d)) +
        ap2 (sumF eqbPowDeltaBody) L (pairT v (succ d)) := by
    let A := firstBlockCountSeq p L u v
    let b := succ d
    let P : Fm PTm (n + 1) :=
      ap2 (sumF exponentBody) (var 0) (pairT (Syn.shift b) (Syn.shift A)) ≐
      Syn.shift p * ap2 (sumF eqbPowDeltaBody) (var 0) (pairT (Syn.shift u) (Syn.shift b)) +
        ap2 (sumF eqbPowDeltaBody) (var 0) (pairT (Syn.shift v) (Syn.shift b))
    have main : Γ ⊢[PRAAx] P.subst (Syn.inst L) := by
      refine qfIndUpTo L trivial ?_ ?_
      · simp only [P, Fm.subst_eq, PTm.subst_add, PTm.subst_mul,
          subst_ap2, subst_pairT, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
        exact (sum_zero _ _).eqTrans
          ((congrAdd ((congrMul (.eqRefl p) (sum_zero _ _)).eqTrans (mul_zero p))
            (sum_zero _ _)).eqTrans (add_zero zero)).eqSymm
      · simp only [P, Fm.subst_eq, PTm.subst_add, PTm.subst_mul,
          subst_ap2, subst_pairT, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
        refine .impI ?_
        let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift L) :: P :: Γ.map Fm.shift
        have hstep := sum_succ' (Γ := Δ) exponentBody (var 0) (pairT (Syn.shift b) (Syn.shift A))
        have hA_eq : Syn.shift A =
            firstBlockCountSeq (Syn.shift p) (Syn.shift L) (Syn.shift u) (Syn.shift v) := by
          simp only [A, firstBlockCountSeq, Syn.shift, subst_sequence, subst_pairT]
        have hent : Δ ⊢[PRAAx]
            inst2 exponentBody (var 0) (pairT (Syn.shift b) (Syn.shift A)) ≐
            (Syn.shift p * eqb (var 0) (Syn.shift u) + eqb (var 0) (Syn.shift v)) *
              pw (Syn.shift b) (var 0) := by
          refine (exponent_body_at (Syn.shift A) (Syn.shift b) (var 0)).eqTrans ?_
          have hA : Δ ⊢[PRAAx] entry (Syn.shift A) (var 0) ≐
              Syn.shift p * eqb (var 0) (Syn.shift u) + eqb (var 0) (Syn.shift v) := by
            rw [hA_eq]
            exact firstBlockCountSeq_at _ _ _ _ _ Prf.hyp0
          exact congrMul hA (.eqRefl _)
        have hsu := sum_succ' (Γ := Δ) eqbPowDeltaBody (var 0) (pairT (Syn.shift u) (Syn.shift b))
        have hsv := sum_succ' (Γ := Δ) eqbPowDeltaBody (var 0) (pairT (Syn.shift v) (Syn.shift b))
        have hiu : Δ ⊢[PRAAx]
            inst2 eqbPowDeltaBody (var 0) (pairT (Syn.shift u) (Syn.shift b)) ≐
              eqb (var 0) (Syn.shift u) * pw (Syn.shift b) (var 0) := by
          simp only [eqbPowDeltaBody, inst2, PTm.subst_mul, subst_eqb_local, subst_pw_local,
            subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact congrMul (congrEqb (.eqRefl _) (fst_pair _ _)) (congrPw (snd_pair _ _) (.eqRefl _))
        have hiv : Δ ⊢[PRAAx]
            inst2 eqbPowDeltaBody (var 0) (pairT (Syn.shift v) (Syn.shift b)) ≐
              eqb (var 0) (Syn.shift v) * pw (Syn.shift b) (var 0) := by
          simp only [eqbPowDeltaBody, inst2, PTm.subst_mul, subst_eqb_local, subst_pw_local,
            subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact congrMul (congrEqb (.eqRefl _) (fst_pair _ _)) (congrPw (snd_pair _ _) (.eqRefl _))
        have ih : Δ ⊢[PRAAx]
            ap2 (sumF exponentBody) (var 0) (pairT (Syn.shift b) (Syn.shift A)) ≐
            Syn.shift p * ap2 (sumF eqbPowDeltaBody) (var 0) (pairT (Syn.shift u) (Syn.shift b)) +
              ap2 (sumF eqbPowDeltaBody) (var 0) (pairT (Syn.shift v) (Syn.shift b)) := Prf.hyp1
        have hL := hstep.eqTrans (congrAdd ih hent)
        have hR := congrAdd
          (congrMul (.eqRefl (Syn.shift p)) (hsu.eqTrans (congrAdd (.eqRefl _) hiu)))
          (hsv.eqTrans (congrAdd (.eqRefl _) hiv))
        have hmid : Δ ⊢[PRAAx]
            (Syn.shift p * ap2 (sumF eqbPowDeltaBody) (var 0) (pairT (Syn.shift u) (Syn.shift b)) +
              ap2 (sumF eqbPowDeltaBody) (var 0) (pairT (Syn.shift v) (Syn.shift b))) +
            (Syn.shift p * eqb (var 0) (Syn.shift u) + eqb (var 0) (Syn.shift v)) *
              pw (Syn.shift b) (var 0) ≐
            Syn.shift p *
              (ap2 (sumF eqbPowDeltaBody) (var 0) (pairT (Syn.shift u) (Syn.shift b)) +
                eqb (var 0) (Syn.shift u) * pw (Syn.shift b) (var 0)) +
            (ap2 (sumF eqbPowDeltaBody) (var 0) (pairT (Syn.shift v) (Syn.shift b)) +
              eqb (var 0) (Syn.shift v) * pw (Syn.shift b) (var 0)) := by
          ipra_ring
        exact hL.eqTrans (hmid.eqTrans hR.eqSymm)
    simpa only [P, A, b, substitutedExponent, Fm.subst_eq, PTm.subst_add, PTm.subst_mul,
      subst_ap2, subst_pairT, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main
  exact h1.eqTrans (congrAdd
    (congrMul (.eqRefl p) (sum_eqb_pow_delta L (succ d) u hu))
    (sum_eqb_pow_delta L (succ d) v hv))

/-- Whenever `p + 1 ≤ d` and `u, v < L`, `firstBlockPlainWord p d u v` is a valid degree-`p + 1`
Kronecker word (covering both `u ≠ v` and `u = v`). -/
theorem firstBlockPlainWord_is_word (p d L u v : PTm n)
    (hd : Γ ⊢[PRAAx] le (succ p) d) (hu : Γ ⊢[PRAAx] lt u L) (hv : Γ ⊢[PRAAx] lt v L) :
    Γ ⊢[PRAAx] word d L (firstBlockPlainWord p d u v) (succ p) :=
  word_of_counts (firstBlockCountSeq p L u v) d L (firstBlockPlainWord p d u v) (succ p)
    (firstBlockCountSeq_substitutedExponent p d L u v hu hv)
    (firstBlockCountSeq_totalDegree p L u v hu hv) hd

/-- Whenever `p + 1 ≤ d` and `u, v < L`, the plain word fits strictly inside the degree block `B_d`. -/
theorem firstBlockPlainWord_lt_block (p d L u v : PTm n)
    (hd : Γ ⊢[PRAAx] le (succ p) d) (hu : Γ ⊢[PRAAx] lt u L) (hv : Γ ⊢[PRAAx] lt v L) :
    Γ ⊢[PRAAx] lt (firstBlockPlainWord p d u v) (wordBlock d L) :=
  word_bound d L (firstBlockPlainWord p d u v) (succ p)
    (firstBlockPlainWord_is_word p d L u v hd hu hv) hd

/-- Exact base-`(d + 1)` digit recovery at every variable index `k < L`. -/
theorem firstBlockPlainWord_digit (p d L u v k : PTm n)
    (hd : Γ ⊢[PRAAx] le (succ p) d) (hu : Γ ⊢[PRAAx] lt u L) (hv : Γ ⊢[PRAAx] lt v L)
    (hk : Γ ⊢[PRAAx] lt k L) :
    Γ ⊢[PRAAx] dg (succ d) k (firstBlockPlainWord p d u v) ≐ p * eqb k u + eqb k v := by
  have hdeg := firstBlockCountSeq_totalDegree p L u v hu hv
  have hle : Γ ⊢[PRAAx] le (totalDegree (firstBlockCountSeq p L u v) L) d :=
    le_congr hdeg.eqSymm (.eqRefl d) hd
  have hdig := substituted_exponent_digit (firstBlockCountSeq p L u v) d L k hle hk
  have hexp := firstBlockCountSeq_substitutedExponent p d L u v hu hv
  have h1 : Γ ⊢[PRAAx] dg (succ d) k (firstBlockPlainWord p d u v) ≐
      dg (succ d) k (substitutedExponent (firstBlockCountSeq p L u v) (succ d) L) :=
    congrAp2 remF (congrAp2 quoF hexp.eqSymm (.eqRefl _)) (.eqRefl _)
  exact h1.eqTrans (hdig.eqTrans (firstBlockCountSeq_at p L u v k hk))

/-- **No-Carry Uniqueness**: no other exponent vector `B` of total degree `≤ d` can share the
packed plain word `p (d + 1)^u + (d + 1)^v` in radix `d + 1`. -/
theorem firstBlockPlainWord_no_carry_unique (B p d L u v k : PTm n)
    (hd : Γ ⊢[PRAAx] le (succ p) d) (hu : Γ ⊢[PRAAx] lt u L) (hv : Γ ⊢[PRAAx] lt v L)
    (hB : Γ ⊢[PRAAx] le (totalDegree B L) d)
    (heq : Γ ⊢[PRAAx] substitutedExponent B (succ d) L ≐ firstBlockPlainWord p d u v)
    (hk : Γ ⊢[PRAAx] lt k L) :
    Γ ⊢[PRAAx] entry B k ≐ p * eqb k u + eqb k v := by
  have hdigB := substituted_exponent_digit B d L k hB hk
  have hcon : Γ ⊢[PRAAx] dg (succ d) k (substitutedExponent B (succ d) L) ≐
      dg (succ d) k (firstBlockPlainWord p d u v) :=
    congrAp2 remF (congrAp2 quoF heq (.eqRefl _)) (.eqRefl _)
  exact hdigB.eqSymm.eqTrans (hcon.eqTrans (firstBlockPlainWord_digit p d L u v k hd hu hv hk))

/-- The full packed address `(p + 1) B_d + p (d + 1)^u + (d + 1)^v` lies strictly inside the
degree-`d` truncation `N_d = B_d · (d + 1)`. -/
theorem firstBlockAddress_lt_wordLength (p d L u v : PTm n)
    (hd : Γ ⊢[PRAAx] le (succ p) d) (hu : Γ ⊢[PRAAx] lt u L) (hv : Γ ⊢[PRAAx] lt v L) :
    Γ ⊢[PRAAx] lt (firstBlockAddress p d L u v) (wordLength d L) := by
  have hlt := firstBlockPlainWord_lt_block p d L u v hd hu hv
  unfold firstBlockAddress wordLength
  ipra_le sl hlt + 𝔞 (wordBlock d L) * sl hd

/-- Exact quotient and remainder of `firstBlockAddress` modulo `B_d = (d + 1)^L`:
its degree block is `p + 1` and its offset is `firstBlockPlainWord p d u v`. -/
theorem firstBlockAddress_div_rem (p d L u v : PTm n)
    (hd : Γ ⊢[PRAAx] le (succ p) d) (hu : Γ ⊢[PRAAx] lt u L) (hv : Γ ⊢[PRAAx] lt v L) :
    Γ ⊢[PRAAx] quo (firstBlockAddress p d L u v) (wordBlock d L) ≐ succ p ⋏
      rem (firstBlockAddress p d L u v) (wordBlock d L) ≐ firstBlockPlainWord p d u v := by
  have hpos := Common.pos_of_one_le (pw_one_le (Common.one_le_succ (Γ := Γ) d) L)
  have hlt := firstBlockPlainWord_lt_block p d L u v hd hu hv
  exact div_mod_unique_at hpos (by unfold firstBlockAddress; ipra_ring) hlt

/-! ## Section 2: First-Block Coefficient Lemma (`M_{u,v} ≡ a · l_u^p · l_v (mod p)`) -/

/-- Iterated freshman's dream modulo a prime `p`: `(x + y)^p ≡ x^p + y^p (mod p)`. -/
theorem freshman_add_mod {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (x y : PTm n) :
    Γ ⊢[PRAAx] rem (pw (x + y) p) p ≐ rem (pw x p + pw y p) p := by
  have hp_pos : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁)
  let P : Fm PTm (n + 1) :=
    rem (pw (Syn.shift x + var 0) (Syn.shift p)) (Syn.shift p) ≐
      rem (pw (Syn.shift x) (Syn.shift p) + pw (var 0) (Syn.shift p)) (Syn.shift p)
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst y) := by
    refine qfIndUpTo y trivial ?_ ?_
    · simp only [P, Fm.subst_eq, subst_ap2, PTm.subst_add,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, rem]
      have h0p : Γ ⊢[PRAAx] pw zero p ≐ zero := by
        have h := (congrAp2 powF hp_pos (.eqRefl zero)).eqTrans (pw_succ zero (pred p))
        exact h.eqTrans (mul_zero _)
      exact (congrAp2 remF (congrPw (add_zero x) (.eqRefl p)) (.eqRefl p)).eqTrans
        (congrAp2 remF ((congrAdd (.eqRefl _) h0p).eqTrans (add_zero _)) (.eqRefl p)).eqSymm
    · simp only [P, Fm.subst_eq, subst_ap2, PTm.subst_add,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift, rem]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift y) :: P :: Γ.map Fm.shift
      have hps : Δ ⊢[PRAAx] prime (Syn.shift p) := (AnalyticNumberTheory.Fermat.prime_shift hp).wk.wk
      have hp_s : Δ ⊢[PRAAx] Syn.shift p ≐ succ (pred (Syn.shift p)) :=
        Common.pos_of_one_le (le_trans Common.one_le_two hps.andE₁)
      have ih : Δ ⊢[PRAAx]
          rem (pw (Syn.shift x + var 0) (Syn.shift p)) (Syn.shift p) ≐
          rem (pw (Syn.shift x) (Syn.shift p) + pw (var 0) (Syn.shift p)) (Syn.shift p) := Prf.hyp1
      have hfr1 := freshman (a := Syn.shift x + var 0) hps
      have hfr2 := freshman (a := var 0) hps
      have hL : Δ ⊢[PRAAx]
          rem (pw (Syn.shift x + succ (var 0)) (Syn.shift p)) (Syn.shift p) ≐
          rem (pw (Syn.shift x + var 0) (Syn.shift p) + one) (Syn.shift p) :=
        (congrAp2 remF (congrPw (add_succ _ _) (.eqRefl _)) (.eqRefl _)).eqTrans
          (hfr1.eqTrans (congrAp2 remF ((add_succ _ zero).eqTrans (congrSucc (add_zero _))).eqSymm (.eqRefl _)))
      have hmid := rem_add_congr hp_s ih (.eqRefl (rem one (Syn.shift p)))
      have hR1 : Δ ⊢[PRAAx]
          rem (pw (Syn.shift x) (Syn.shift p) + pw (var 0) (Syn.shift p) + one) (Syn.shift p) ≐
          rem (pw (Syn.shift x) (Syn.shift p) + (pw (var 0) (Syn.shift p) + one)) (Syn.shift p) :=
        congrAp2 remF (add_assoc _ _ _) (.eqRefl _)
      have hR2 := rem_add_congr hp_s (.eqRefl (rem (pw (Syn.shift x) (Syn.shift p)) (Syn.shift p)))
        ((congrAp2 remF ((add_succ _ zero).eqTrans (congrSucc (add_zero _))) (.eqRefl _)).eqTrans hfr2.eqSymm)
      exact hL.eqTrans (hmid.eqTrans (hR1.eqTrans hR2))
  simpa only [P, Fm.subst_eq, subst_ap2, subst_pw_local, PTm.subst_add,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, rem] using main

/-- Number of ordered `(p + 1)`-tuples yielding `z_u^p z_v`: `1` when `u = v`, `p + 1` when `u ≠ v`. -/
def firstBlockMultiplicity (p u v : PTm n) : PTm n :=
  one + monus one (eqb u v) * p

/-- Regardless of whether `u = v` or `u ≠ v`, `firstBlockMultiplicity p u v ≡ 1 (mod p)`. -/
theorem firstBlockMultiplicity_mod_p (p u v : PTm n) (hp2 : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] rem (firstBlockMultiplicity p u v) p ≐ one := by
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans Common.one_le_two hp2
  have hp_pos := Common.pos_of_one_le hp1
  refine .orE (eq_or_ne u v) ?_ ?_
  · let Δ : List (Fm PTm n) := (u ≐ v) :: Γ
    have hm : Δ ⊢[PRAAx] firstBlockMultiplicity p u v ≐ one := by
      unfold firstBlockMultiplicity
      exact (congrAdd (.eqRefl one) ((congrMul ((congrMonus (.eqRefl one) (eqb_of_eq Prf.hyp0)).eqTrans
        (monus_self one)) (.eqRefl p)).eqTrans (zero_mul p))).eqTrans (add_zero one)
    exact (congrAp2 remF hm (.eqRefl p)).eqTrans (rem_eq_self_of_lt hp1.wk hp2.wk)
  · let Δ : List (Fm PTm n) := neg (u ≐ v) :: Γ
    have hm : Δ ⊢[PRAAx] firstBlockMultiplicity p u v ≐ p * one + one := by
      unfold firstBlockMultiplicity
      exact (congrAdd (.eqRefl one) ((congrMul ((congrMonus (.eqRefl one) (eqb_of_ne Prf.hyp0)).eqTrans
        (monus_zero one)) (.eqRefl p)).eqTrans (one_mul p))).eqTrans (by ipra_ring)
    exact (div_mod_unique_at hp_pos.wk hm hp2.wk).andE₂

/-- **First-Block Coefficient Lemma (`M_{u,v} ≡ a · l_u^p · l_v (mod p)`)**:
holds uniformly for both `u = v` and `u ≠ v`. -/
theorem first_block_coeff_mod_p (p a lu lv u v : PTm n) (hp2 : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] rem (a * firstBlockMultiplicity p u v * (pw lu p * lv)) p ≐
      rem (a * (pw lu p * lv)) p := by
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans Common.one_le_two hp2
  have hp_pos := Common.pos_of_one_le hp1
  have hm := (firstBlockMultiplicity_mod_p p u v hp2).eqTrans (rem_eq_self_of_lt hp1 hp2).eqSymm
  have h1 : Γ ⊢[PRAAx]
      rem (a * firstBlockMultiplicity p u v * (pw lu p * lv)) p ≐
      rem (firstBlockMultiplicity p u v * (a * (pw lu p * lv))) p :=
    congrAp2 remF (by ipra_ring) (.eqRefl p)
  have h2 := rem_mul_congr_both hp_pos hm (.eqRefl (rem (a * (pw lu p * lv)) p))
  exact h1.eqTrans (h2.eqTrans (congrAp2 remF (one_mul _) (.eqRefl p)))

/-- Over `𝔽_p`, the scalar first-block coefficient matrix is automatically symmetric by Fermat's
little theorem: `M_{u,v} ≡ M_{v,u} (mod p)`. -/
theorem first_block_coeff_fermat_symm {p : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (a lu lv u v : PTm n) :
    Γ ⊢[PRAAx] rem (a * firstBlockMultiplicity p u v * (pw lu p * lv)) p ≐
      rem (a * firstBlockMultiplicity p v u * (pw lv p * lu)) p := by
  have hp2 : Γ ⊢[PRAAx] le two p := hp.andE₁
  have hp_pos := Common.pos_of_one_le (le_trans Common.one_le_two hp2)
  have hl := first_block_coeff_mod_p p a lu lv u v hp2
  have hr := first_block_coeff_mod_p p a lv lu v u hp2
  have hf1 := rem_mul_congr_both hp_pos (fermat_at hp lu) (.eqRefl (rem lv p))
  have hf2 := rem_mul_congr_both hp_pos (fermat_at hp lv) (.eqRefl (rem lu p))
  have hmid : Γ ⊢[PRAAx] rem (pw lu p * lv) p ≐ rem (pw lv p * lu) p :=
    hf1.eqTrans ((congrAp2 remF (mul_comm lu lv) (.eqRefl p)).eqTrans hf2.eqSymm)
  exact hl.eqTrans ((rem_mul_congr_both hp_pos (.eqRefl (rem a p)) hmid).eqTrans hr.eqSymm)

/-- Every `2 × 2` minor of the rank-1 first-block matrix `a · l_u^p · l_v` vanishes modulo `p`. -/
theorem first_block_rank_one_minor_mod_p (p a lu1 lu2 lv1 lv2 : PTm n) :
    Γ ⊢[PRAAx] rem ((a * (pw lu1 p * lv1)) * (a * (pw lu2 p * lv2))) p ≐
      rem ((a * (pw lu1 p * lv2)) * (a * (pw lu2 p * lv1))) p :=
  congrAp2 remF (by ipra_ring) (.eqRefl p)

/-! ## Section 3: Four-Site Asymmetric Extension Contraction vs Scalar Symmetry Obstruction -/

/-- Coordinate `c ∈ {0, 1, 2, 3}` of `w^i` in `𝔽_3[w]/(1 + w + w^2 + w^3 + w^4)`. -/
def fifthRootCoord (i c : PTm n) : PTm n :=
  let r := rem i (num 5)
  eqb r (num 4) * two + monus one (eqb r (num 4)) * eqb r c

/-- Two-variable body for the 5-site cyclotomic trace sum over `j = 0 .. 4`. -/
def extensionCoordBody : PTm 2 :=
  fifthRootCoord (var 0 * fstT (var 1)) (sndT (var 1))

/-- Explicit unrolled 5-term cyclotomic contraction sum `∑_{j = 0}^4 (w^{j · k})_c`. -/
def extensionCoordSum (k c : PTm n) : PTm n :=
  fifthRootCoord (zero * k) c +
  fifthRootCoord (one * k) c +
  fifthRootCoord (two * k) c +
  fifthRootCoord (num 3 * k) c +
  fifthRootCoord (num 4 * k) c

/-- The unrolled 5-term sum matches the bounded `sumF` sum over `j < 5`. -/
theorem extensionCoordSum_eq_sumF (k c : PTm n) :
    Γ ⊢[PRAAx] extensionCoordSum k c ≐ ap2 (sumF extensionCoordBody) (num 5) (pairT k c) := by
  have hat (j : PTm n) : Γ ⊢[PRAAx] inst2 extensionCoordBody j (pairT k c) ≐ fifthRootCoord (j * k) c := by
    simp only [extensionCoordBody, fifthRootCoord, inst2, PTm.subst_add, PTm.subst_mul,
      PTm.subst_monus, subst_eqb_local, subst_ap2, subst_fstT, subst_sndT,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, rem, num, two, one]
    have hk := fst_pair (Γ := Γ) k c
    have hc := snd_pair (Γ := Γ) k c
    have hr := congrAp2 remF (congrMul (.eqRefl j) hk) (.eqRefl (num 5))
    exact congrAdd (congrMul (congrEqb hr (.eqRefl _)) (.eqRefl _))
      (congrMul (congrMonus (.eqRefl _) (congrEqb hr (.eqRefl _))) (congrEqb hr hc))
  have s5 := (sum_succ' (Γ := Γ) extensionCoordBody (num 4) (pairT k c)).eqTrans (congrAdd (.eqRefl _) (hat (num 4)))
  have s4 := (sum_succ' (Γ := Γ) extensionCoordBody (num 3) (pairT k c)).eqTrans (congrAdd (.eqRefl _) (hat (num 3)))
  have s3 := (sum_succ' (Γ := Γ) extensionCoordBody two (pairT k c)).eqTrans (congrAdd (.eqRefl _) (hat two))
  have s2 := (sum_succ' (Γ := Γ) extensionCoordBody one (pairT k c)).eqTrans (congrAdd (.eqRefl _) (hat one))
  have s1 := (sum_succ' (Γ := Γ) extensionCoordBody zero (pairT k c)).eqTrans (congrAdd (sum_zero _ _) (hat zero))
  have h1 := s1.eqTrans (zero_add _)
  have h2 := s2.eqTrans (congrAdd h1 (.eqRefl _))
  have h3 := s3.eqTrans (congrAdd h2 (.eqRefl _))
  have h4 := s4.eqTrans (congrAdd h3 (.eqRefl _))
  have h5 := s5.eqTrans (congrAdd h4 (.eqRefl _))
  exact h5.eqSymm

/-- Normalized coordinate `c` of `(1/5) ∑_{j = 0}^4 w^{j (3u + v)}` modulo `3` (`5^{-1} ≡ 2 mod 3`). -/
def extensionFourCoord (c u v : PTm n) : PTm n :=
  rem (two * extensionCoordSum (num 3 * u + v) c) (num 3)

/-- Scalar (coordinate `0`) entry of the four-site extension contraction modulo `3`. -/
def extensionFourCell (u v : PTm n) : PTm n := extensionFourCoord zero u v

/-- Directed partner indicator `[5 ∣ (3u + v)]` matching `Frontier.partners`. -/
def fourCyclePartner (u v : PTm n) : PTm n :=
  eqb (rem (num 3 * u + v) (num 5)) zero

private theorem fifthRootCoord_mod_five (j k c : PTm n) :
    Γ ⊢[PRAAx] fifthRootCoord (j * k) c ≐ fifthRootCoord (j * rem k (num 5)) c := by
  have h5p : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (pred (num 5)) :=
    Common.pos_of_one_le (OrderTactics.one_le_num (k := 5) (by omega))
  have hr : Γ ⊢[PRAAx] rem (j * k) (num 5) ≐ rem (j * rem k (num 5)) (num 5) :=
    rem_mul_congr_both h5p (.eqRefl (rem j (num 5))) (Division.rem_idempotent h5p).eqSymm
  unfold fifthRootCoord
  exact congrAdd (congrMul (congrEqb hr (.eqRefl _)) (.eqRefl _))
    (congrMul (congrMonus (.eqRefl _) (congrEqb hr (.eqRefl _))) (congrEqb hr (.eqRefl c)))

private theorem extensionFourCoord_mod_five (c u v : PTm n) :
    Γ ⊢[PRAAx] extensionFourCoord c u v ≐
      rem (two * extensionCoordSum (rem (num 3 * u + v) (num 5)) c) (num 3) := by
  unfold extensionFourCoord extensionCoordSum
  refine congrAp2 remF (congrMul (.eqRefl two) ?_) (.eqRefl (num 3))
  exact congrAdd (congrAdd (congrAdd (congrAdd
    (fifthRootCoord_mod_five zero _ c)
    (fifthRootCoord_mod_five one _ c))
    (fifthRootCoord_mod_five two _ c))
    (fifthRootCoord_mod_five (num 3) _ c))
    (fifthRootCoord_mod_five (num 4) _ c)

private theorem rem_five_cases (x : PTm n) :
    Γ ⊢[PRAAx] (rem x (num 5) ≐ zero) ⋎ (rem x (num 5) ≐ one) ⋎ (rem x (num 5) ≐ two) ⋎
      (rem x (num 5) ≐ num 3) ⋎ (rem x (num 5) ≐ num 4) := by
  have hlt : Γ ⊢[PRAAx] lt (rem x (num 5)) (num 5) :=
    rem_lt_local x (num 5) (OrderTactics.one_le_num (k := 5) (by omega))
  let r := rem x (num 5)
  refine .orE (zero_or_succ r) (.orI₁ Prf.hyp0) (.orI₂ ?_)
  have hr1 : ((r ≐ succ (pred r)) :: Γ) ⊢[PRAAx] lt (pred r) (num 4) :=
    Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (num 5)) hlt.wk)
  refine .orE (zero_or_succ (pred r)) (.orI₁ (Prf.hyp0.wk.eqTrans (congrSucc Prf.hyp0))) (.orI₂ ?_)
  have hr2 : _ ⊢[PRAAx] lt (pred (pred r)) (num 3) :=
    Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (num 4)) hr1.wk)
  refine .orE (zero_or_succ (pred (pred r)))
    (.orI₁ (Prf.hyp0.wk.wk.eqTrans (congrSucc (Prf.hyp0.wk.eqTrans (congrSucc Prf.hyp0))))) (.orI₂ ?_)
  have hr3 : _ ⊢[PRAAx] lt (pred (pred (pred r))) two :=
    Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (num 3)) hr2.wk)
  refine .orE (zero_or_succ (pred (pred (pred r))))
    (.orI₁ (Prf.hyp0.wk.wk.wk.eqTrans (congrSucc (Prf.hyp0.wk.wk.eqTrans (congrSucc
      (Prf.hyp0.wk.eqTrans (congrSucc Prf.hyp0))))))) (.orI₂ ?_)
  have hr4' : _ ⊢[PRAAx] lt (pred (pred (pred (pred r)))) one :=
    Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl two) hr3.wk)
  have hr4 : _ ⊢[PRAAx] pred (pred (pred (pred r))) ≐ zero :=
    le_antisymm (Order.le_of_lt_succ hr4') (zero_le _)
  exact Prf.hyp0.wk.wk.wk.eqTrans (congrSucc (Prf.hyp0.wk.wk.eqTrans (congrSucc
    (Prf.hyp0.wk.eqTrans (congrSucc (Prf.hyp0.eqTrans (congrSucc hr4)))))))

private theorem num_add_eq (a b : ℕ) : Γ ⊢[PRAAx] (num (a + b) : PTm n) ≐ num a + num b := by
  induction b with
  | zero => exact (add_zero (num a)).eqSymm
  | succ b ih => exact (congrSucc ih).eqTrans (add_succ (num a) (num b)).eqSymm

private theorem num_mul_eq (a b : ℕ) : Γ ⊢[PRAAx] (num (a * b) : PTm n) ≐ num a * num b := by
  induction b with
  | zero => exact (mul_zero (num a)).eqSymm
  | succ b ih =>
    rw [Nat.mul_succ]
    exact ((num_add_eq (a * b) a).eqTrans (congrAdd ih (.eqRefl (num a)))).eqTrans (mul_succ (num a) (num b)).eqSymm

private theorem fifthRootCoord_eval (a b : ℕ) (ha : a < 5) (hb : b < 4) :
    Γ ⊢[PRAAx] fifthRootCoord (num a : PTm n) (num b) ≐
      num (if a = 4 then 2 else if a = b then 1 else 0) := by
  have h5p : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (pred (num 5)) :=
    Common.pos_of_one_le (OrderTactics.one_le_num (k := 5) (by omega))
  have hr : Γ ⊢[PRAAx] rem (num a : PTm n) (num 5) ≐ num a :=
    rem_eq_self_of_lt (OrderTactics.one_le_num (k := 5) (by omega))
      (OrderTactics.num_le_num (a := a + 1) (b := 5) ha)
  unfold fifthRootCoord
  have hsub : Γ ⊢[PRAAx]
      eqb (rem (num a : PTm n) (num 5)) (num 4) * two +
        monus one (eqb (rem (num a : PTm n) (num 5)) (num 4)) *
          eqb (rem (num a : PTm n) (num 5)) (num b) ≐
      eqb (num a : PTm n) (num 4) * two +
        monus one (eqb (num a : PTm n) (num 4)) * eqb (num a : PTm n) (num b) :=
    congrAdd (congrMul (congrEqb hr (.eqRefl _)) (.eqRefl _))
      (congrMul (congrMonus (.eqRefl _) (congrEqb hr (.eqRefl _))) (congrEqb hr (.eqRefl _)))
  refine hsub.eqTrans ?_
  by_cases h4 : a = 4
  · subst h4
    have he1 := eqb_of_eq (Γ := Γ) (.eqRefl (num 4 : PTm n))
    simp only [↓reduceIte]
    exact (congrAdd ((congrMul he1 (.eqRefl two)).eqTrans (one_mul two))
      ((congrMul ((congrMonus (.eqRefl one) he1).eqTrans (monus_self one)) (.eqRefl _)).eqTrans
        (zero_mul _))).eqTrans (add_zero two)
  · have hne4 : Γ ⊢[PRAAx] neg ((num a : PTm n) ≐ num 4) := by
      have : a < 4 := by omega
      exact Common.ne_of_lt (OrderTactics.num_le_num (a := a + 1) (b := 4) this)
    have he0 := eqb_of_ne hne4
    simp only [h4, ↓reduceIte]
    have hpref : Γ ⊢[PRAAx]
        eqb (num a : PTm n) (num 4) * two +
          monus one (eqb (num a : PTm n) (num 4)) * eqb (num a : PTm n) (num b) ≐
        eqb (num a : PTm n) (num b) :=
      (congrAdd ((congrMul he0 (.eqRefl two)).eqTrans (zero_mul two))
        ((congrMul ((congrMonus (.eqRefl one) he0).eqTrans (monus_zero one)) (.eqRefl _)).eqTrans
          (one_mul _))).eqTrans (zero_add _)
    refine hpref.eqTrans ?_
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; exact eqb_of_eq (.eqRefl _)
    · simp only [hab, ↓reduceIte]
      rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
      · exact eqb_of_ne (Common.ne_of_lt (OrderTactics.num_le_num (a := a + 1) (b := b) hlt))
      · exact eqb_of_ne (Order.ne_symm (Common.ne_of_lt (OrderTactics.num_le_num (a := b + 1) (b := a) hgt)))

private theorem extensionFourCoord_num (r c : ℕ) (hr : r < 5) (hc : c < 4) :
    Γ ⊢[PRAAx] rem (two * extensionCoordSum (num r : PTm n) (num c)) (num 3) ≐
      num (if r = 0 ∧ c = 0 then 1 else 0) := by
  have hterm (j : ℕ) : Γ ⊢[PRAAx]
      fifthRootCoord (num j * num r : PTm n) (num c) ≐
      num (if (j * r) % 5 = 4 then 2 else if (j * r) % 5 = c then 1 else 0) := by
    have hmul : Γ ⊢[PRAAx] (num j * num r : PTm n) ≐ num (j * r) :=
      (num_mul_eq j r).eqSymm
    have h5p : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (pred (num 5)) :=
      Common.pos_of_one_le (OrderTactics.one_le_num (k := 5) (by omega))
    have hmod : Γ ⊢[PRAAx] rem (num (j * r) : PTm n) (num 5) ≐ num ((j * r) % 5) := by
      have hdiv : Γ ⊢[PRAAx] (num (j * r) : PTm n) ≐ num 5 * num ((j * r) / 5) + num ((j * r) % 5) := by
        have heq : j * r = 5 * ((j * r) / 5) + (j * r) % 5 := (Nat.div_add_mod (j * r) 5).symm
        nth_rw 1 [heq]
        exact (num_add_eq _ _).eqTrans (congrAdd (num_mul_eq 5 _) (.eqRefl _))
      exact (div_mod_unique_at h5p hdiv (OrderTactics.num_le_num (a := (j * r) % 5 + 1) (b := 5)
        (Nat.mod_lt _ (by omega)))).andE₂
    have hcon : Γ ⊢[PRAAx] fifthRootCoord (num j * num r : PTm n) (num c) ≐
        fifthRootCoord (num ((j * r) % 5) : PTm n) (num c) := by
      have hr2 : Γ ⊢[PRAAx] rem (num j * num r : PTm n) (num 5) ≐
          rem (num ((j * r) % 5) : PTm n) (num 5) :=
        (congrAp2 remF hmul (.eqRefl _)).eqTrans (hmod.eqTrans
          (rem_eq_self_of_lt (OrderTactics.one_le_num (k := 5) (by omega))
            (OrderTactics.num_le_num (a := (j * r) % 5 + 1) (b := 5) (Nat.mod_lt _ (by omega)))).eqSymm)
      unfold fifthRootCoord
      exact congrAdd (congrMul (congrEqb hr2 (.eqRefl _)) (.eqRefl _))
        (congrMul (congrMonus (.eqRefl _) (congrEqb hr2 (.eqRefl _))) (congrEqb hr2 (.eqRefl _)))
    exact hcon.eqTrans (fifthRootCoord_eval ((j * r) % 5) c (Nat.mod_lt _ (by omega)) hc)
  have hsum : Γ ⊢[PRAAx] extensionCoordSum (num r : PTm n) (num c) ≐
      num (∑ j ∈ Finset.range 5, (if (j * r) % 5 = 4 then 2 else if (j * r) % 5 = c then 1 else 0)) := by
    unfold extensionCoordSum
    have htot := congrAdd (congrAdd (congrAdd (congrAdd (hterm 0) (hterm 1)) (hterm 2)) (hterm 3)) (hterm 4)
    have hjoin : Γ ⊢[PRAAx]
        (num (if (0 * r) % 5 = 4 then 2 else if (0 * r) % 5 = c then 1 else 0) +
         num (if (1 * r) % 5 = 4 then 2 else if (1 * r) % 5 = c then 1 else 0) +
         num (if (2 * r) % 5 = 4 then 2 else if (2 * r) % 5 = c then 1 else 0) +
         num (if (3 * r) % 5 = 4 then 2 else if (3 * r) % 5 = c then 1 else 0) +
         num (if (4 * r) % 5 = 4 then 2 else if (4 * r) % 5 = c then 1 else 0) : PTm n) ≐
        num (∑ j ∈ Finset.range 5, (if (j * r) % 5 = 4 then 2 else if (j * r) % 5 = c then 1 else 0)) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
      let t0 := if (0 * r) % 5 = 4 then 2 else if (0 * r) % 5 = c then 1 else 0
      let t1 := if (1 * r) % 5 = 4 then 2 else if (1 * r) % 5 = c then 1 else 0
      let t2 := if (2 * r) % 5 = 4 then 2 else if (2 * r) % 5 = c then 1 else 0
      let t3 := if (3 * r) % 5 = 4 then 2 else if (3 * r) % 5 = c then 1 else 0
      let t4 := if (4 * r) % 5 = 4 then 2 else if (4 * r) % 5 = c then 1 else 0
      have a1 := (num_add_eq (Γ := Γ) t0 t1).eqSymm
      have a2 := (congrAdd a1 (.eqRefl (num t2))).eqTrans (num_add_eq (t0 + t1) t2).eqSymm
      have a3 := (congrAdd a2 (.eqRefl (num t3))).eqTrans (num_add_eq (t0 + t1 + t2) t3).eqSymm
      exact (congrAdd a3 (.eqRefl (num t4))).eqTrans (num_add_eq (t0 + t1 + t2 + t3) t4).eqSymm
    exact htot.eqTrans hjoin
  let S := ∑ j ∈ Finset.range 5, (if (j * r) % 5 = 4 then 2 else if (j * r) % 5 = c then 1 else 0)
  have h3p : Γ ⊢[PRAAx] (num 3 : PTm n) ≐ succ (pred (num 3)) :=
    Common.pos_of_one_le (OrderTactics.one_le_num (k := 3) (by omega))
  have hcalc : (2 * S) % 3 = if r = 0 ∧ c = 0 then 1 else 0 := by
    have hfin : ∀ (a : Fin 5) (b : Fin 4),
        (2 * ∑ j ∈ Finset.range 5,
          (if (j * a.val) % 5 = 4 then 2 else if (j * a.val) % 5 = b.val then 1 else 0)) % 3 =
        if a.val = 0 ∧ b.val = 0 then 1 else 0 := by decide
    exact hfin ⟨r, hr⟩ ⟨c, hc⟩
  have hdiv : Γ ⊢[PRAAx] two * num S ≐ num 3 * num ((2 * S) / 3) + num (if r = 0 ∧ c = 0 then 1 else 0) := by
    rw [← hcalc]
    have heq3 : 2 * S = 3 * ((2 * S) / 3) + (2 * S) % 3 := (Nat.div_add_mod (2 * S) 3).symm
    refine (num_mul_eq 2 S).eqSymm.eqTrans ?_
    nth_rw 1 [heq3]
    exact (num_add_eq _ _).eqTrans (congrAdd (num_mul_eq 3 _) (.eqRefl _))
  exact (congrAp2 remF (congrMul (.eqRefl two) hsum) (.eqRefl (num 3))).eqTrans
    ((div_mod_unique_at h3p hdiv (by
      by_cases hrc : r = 0 ∧ c = 0
      · simp only [hrc]; exact OrderTactics.num_le_num (a := 2) (b := 3) (by omega)
      · simp only [hrc]; exact OrderTactics.num_le_num (a := 1) (b := 3) (by omega))).andE₂)

/-- After summing over the 5 cyclotomic sites, all three non-scalar coordinates `1, 2, 3` vanish
modulo `3` for every `(u, v)`. -/
theorem extensionFourCoord_higher_zero (u v : PTm n) :
    Γ ⊢[PRAAx] extensionFourCoord one u v ≐ zero ⋏
      extensionFourCoord two u v ≐ zero ⋏ extensionFourCoord (num 3) u v ≐ zero := by
  have one_coord (c : ℕ) (hc1 : 1 ≤ c) (hc4 : c < 4) :
      Γ ⊢[PRAAx] extensionFourCoord (num c) u v ≐ zero := by
    refine (extensionFourCoord_mod_five (num c) u v).eqTrans ?_
    have hcase (r : ℕ) (hr : r < 5) (Δ : List (Fm PTm n))
        (he : Δ ⊢[PRAAx] rem (num 3 * u + v) (num 5) ≐ num r) :
        Δ ⊢[PRAAx] rem (two * extensionCoordSum (rem (num 3 * u + v) (num 5)) (num c)) (num 3) ≐ zero := by
      have hcon : Δ ⊢[PRAAx]
          rem (two * extensionCoordSum (rem (num 3 * u + v) (num 5)) (num c)) (num 3) ≐
          rem (two * extensionCoordSum (num r) (num c)) (num 3) := by
        unfold extensionCoordSum
        refine congrAp2 remF (congrMul (.eqRefl two) ?_) (.eqRefl (num 3))
        have hstep (j : PTm n) : Δ ⊢[PRAAx]
            fifthRootCoord (j * rem (num 3 * u + v) (num 5)) (num c) ≐
            fifthRootCoord (j * num r) (num c) := by
          unfold fifthRootCoord
          have hr' := congrAp2 remF (congrMul (.eqRefl j) he) (.eqRefl (num 5))
          exact congrAdd (congrMul (congrEqb hr' (.eqRefl _)) (.eqRefl _))
            (congrMul (congrMonus (.eqRefl _) (congrEqb hr' (.eqRefl _))) (congrEqb hr' (.eqRefl _)))
        exact congrAdd (congrAdd (congrAdd (congrAdd
          (hstep zero) (hstep one)) (hstep two)) (hstep (num 3))) (hstep (num 4))
      have hval := extensionFourCoord_num (Γ := Δ) r c hr hc4
      have hne0 : ¬ (r = 0 ∧ c = 0) := by omega
      simp only [hne0, ↓reduceIte] at hval
      exact hcon.eqTrans hval
    refine .orE (rem_five_cases (num 3 * u + v)) (hcase 0 (by omega) _ Prf.hyp0) ?_
    refine .orE Prf.hyp0 (hcase 1 (by omega) _ Prf.hyp0) ?_
    refine .orE Prf.hyp0 (hcase 2 (by omega) _ Prf.hyp0) ?_
    refine .orE Prf.hyp0 (hcase 3 (by omega) _ Prf.hyp0) (hcase 4 (by omega) _ Prf.hyp0)
  exact .andI (one_coord 1 (by omega) (by omega))
    (.andI (one_coord 2 (by omega) (by omega)) (one_coord 3 (by omega) (by omega)))

/-- The scalar (coordinate `0`) entry of the 5-site cyclotomic contraction equals the directed
partner indicator `[5 ∣ (3u + v)]` for all `u, v`. -/
theorem extensionFourCell_eq_partner (u v : PTm n) :
    Γ ⊢[PRAAx] extensionFourCell u v ≐ fourCyclePartner u v := by
  unfold extensionFourCell fourCyclePartner
  refine (extensionFourCoord_mod_five zero u v).eqTrans ?_
  have hcase (r : ℕ) (hr : r < 5) (Δ : List (Fm PTm n))
      (he : Δ ⊢[PRAAx] rem (num 3 * u + v) (num 5) ≐ num r) :
      Δ ⊢[PRAAx] rem (two * extensionCoordSum (rem (num 3 * u + v) (num 5)) zero) (num 3) ≐
        eqb (rem (num 3 * u + v) (num 5)) zero := by
    have hcon : Δ ⊢[PRAAx]
        rem (two * extensionCoordSum (rem (num 3 * u + v) (num 5)) zero) (num 3) ≐
        rem (two * extensionCoordSum (num r) zero) (num 3) := by
      unfold extensionCoordSum
      refine congrAp2 remF (congrMul (.eqRefl two) ?_) (.eqRefl (num 3))
      have hstep (j : PTm n) : Δ ⊢[PRAAx]
          fifthRootCoord (j * rem (num 3 * u + v) (num 5)) zero ≐
          fifthRootCoord (j * num r) zero := by
        unfold fifthRootCoord
        have hr' := congrAp2 remF (congrMul (.eqRefl j) he) (.eqRefl (num 5))
        exact congrAdd (congrMul (congrEqb hr' (.eqRefl _)) (.eqRefl _))
          (congrMul (congrMonus (.eqRefl _) (congrEqb hr' (.eqRefl _))) (congrEqb hr' (.eqRefl _)))
      exact congrAdd (congrAdd (congrAdd (congrAdd
        (hstep zero) (hstep one)) (hstep two)) (hstep (num 3))) (hstep (num 4))
    have hval := extensionFourCoord_num (Γ := Δ) r 0 hr (by omega)
    by_cases hr0 : r = 0
    · subst hr0
      simp only [and_self, ↓reduceIte] at hval
      exact hcon.eqTrans (hval.eqTrans (eqb_of_eq he).eqSymm)
    · simp only [hr0, false_and, ↓reduceIte] at hval
      have hne : Δ ⊢[PRAAx] neg (rem (num 3 * u + v) (num 5) ≐ zero) :=
        .impI ((Order.ne_symm (Common.ne_of_lt (OrderTactics.one_le_num (k := r) (by omega)))).impE
          (he.wk.eqSymm.eqTrans Prf.hyp0))
      exact hcon.eqTrans (hval.eqTrans (eqb_of_ne hne).eqSymm)
  refine .orE (rem_five_cases (num 3 * u + v)) (hcase 0 (by omega) _ Prf.hyp0) ?_
  refine .orE Prf.hyp0 (hcase 1 (by omega) _ Prf.hyp0) ?_
  refine .orE Prf.hyp0 (hcase 2 (by omega) _ Prf.hyp0) ?_
  refine .orE Prf.hyp0 (hcase 3 (by omega) _ Prf.hyp0) (hcase 4 (by omega) _ Prf.hyp0)

/-- The contracted four-site extension cell is asymmetric: `1` at `(1, 2)` and `0` at `(2, 1)`. -/
theorem extensionFourCell_asymmetric :
    Γ ⊢[PRAAx] extensionFourCell one two ≐ one ⋏ extensionFourCell two one ≐ zero := by
  have h5p : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (pred (num 5)) :=
    Common.pos_of_one_le (OrderTactics.one_le_num (k := 5) (by omega))
  have h12 : Γ ⊢[PRAAx] fourCyclePartner one two ≐ one := by
    unfold fourCyclePartner
    have hd : Γ ⊢[PRAAx] (num 3 : PTm n) * one + two ≐ num 5 * one + zero := by
      apply deriveNat; ipra_simps; norm_num
    exact eqb_of_eq (div_mod_unique_at h5p hd (OrderTactics.num_le_num (a := 1) (b := 5) (by omega))).andE₂
  have h21 : Γ ⊢[PRAAx] fourCyclePartner two one ≐ zero := by
    unfold fourCyclePartner
    have hd : Γ ⊢[PRAAx] (num 3 : PTm n) * two + one ≐ num 5 * one + two := by
      apply deriveNat; ipra_simps; norm_num
    have hr := (div_mod_unique_at h5p hd (OrderTactics.num_le_num (a := 3) (b := 5) (by omega))).andE₂
    exact eqb_of_ne (.impI (succ_ne_zero (hr.wk.eqSymm.eqTrans Prf.hyp0)))
  exact .andI ((extensionFourCell_eq_partner one two).eqTrans h12)
    ((extensionFourCell_eq_partner two one).eqTrans h21)

/-- Lightweight body of a scalar weighted Frobenius-1 diagonal sum modulo `3`. -/
def scalarFourCellBody : PTm 2 :=
  entry (fstT (fstT (var 1))) (var 0) *
    (pw (entry (entry (sndT (fstT (var 1))) (var 0)) (fstT (sndT (var 1)))) (num 3) *
     entry (entry (sndT (fstT (var 1))) (var 0)) (sndT (sndT (var 1))))

/-- Scalar weighted Frobenius-1 diagonal sum modulo `3`: `∑_{i < N} a_i l_{i,u}^3 l_{i,v} mod 3`. -/
def scalarFourCell (a l N u v : PTm n) : PTm n :=
  rem (ap2 (sumF scalarFourCellBody) N (pairT (pairT a l) (pairT u v))) (num 3)

/-- Fermat's identity modulo `3`: `x^3 ≡ x (mod 3)`. -/
theorem cube_rem_three (x : PTm n) : Γ ⊢[PRAAx] rem (pw x (num 3)) (num 3) ≐ rem x (num 3) := by
  have h3p : Γ ⊢[PRAAx] (num 3 : PTm n) ≐ succ (pred (num 3)) :=
    Common.pos_of_one_le (OrderTactics.one_le_num (k := 3) (by omega))
  have hpow : Γ ⊢[PRAAx] pw x (num 3) ≐ x * (x * x) := by
    have s3 := pw_succ (Γ := Γ) x two
    have s2 := pw_succ (Γ := Γ) x one
    have s1 := (pw_succ (Γ := Γ) x zero).eqTrans
      ((congrMul (pw_zero x) (.eqRefl x)).eqTrans (one_mul x))
    exact s3.eqTrans ((congrMul (s2.eqTrans (congrMul s1 (.eqRefl x))) (.eqRefl x)).eqTrans (by ipra_ring))
  let r := rem x (num 3)
  have hred : Γ ⊢[PRAAx] rem (pw x (num 3)) (num 3) ≐ rem (r * (r * r)) (num 3) := by
    have hr_id := (Division.rem_idempotent (x := x) h3p).eqSymm
    have hrr := rem_mul_congr_both h3p hr_id hr_id
    have hrrr := rem_mul_congr_both h3p hr_id hrr
    exact (congrAp2 remF hpow (.eqRefl (num 3))).eqTrans hrrr
  have hlt : Γ ⊢[PRAAx] lt r (num 3) :=
    rem_lt_local x (num 3) (OrderTactics.one_le_num (k := 3) (by omega))
  have hcases : Γ ⊢[PRAAx] (r ≐ zero) ⋎ (r ≐ one) ⋎ (r ≐ two) := by
    refine .orE (zero_or_succ r) (.orI₁ Prf.hyp0) (.orI₂ ?_)
    have hr1 : ((r ≐ succ (pred r)) :: Γ) ⊢[PRAAx] lt (pred r) two :=
      Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl (num 3)) hlt.wk)
    refine .orE (zero_or_succ (pred r)) (.orI₁ (Prf.hyp0.wk.eqTrans (congrSucc Prf.hyp0))) (.orI₂ ?_)
    have hr2' : _ ⊢[PRAAx] lt (pred (pred r)) one :=
      Order.le_of_lt_succ (lt_congr Prf.hyp0 (.eqRefl two) hr1.wk)
    have hr2 : _ ⊢[PRAAx] pred (pred r) ≐ zero :=
      le_antisymm (Order.le_of_lt_succ hr2') (zero_le _)
    exact Prf.hyp0.wk.eqTrans (congrSucc (Prf.hyp0.eqTrans (congrSucc hr2)))
  refine hred.eqTrans ?_
  refine .orE hcases ?_ ?_
  · have hm : ((r ≐ zero) :: Γ) ⊢[PRAAx] r * (r * r) ≐ zero :=
      (congrMul Prf.hyp0 (congrMul Prf.hyp0 Prf.hyp0)).eqTrans (zero_mul _)
    exact (congrAp2 remF hm (.eqRefl _)).eqTrans
      ((rem_eq_self_of_lt (OrderTactics.one_le_num (k := 3) (by omega))
        (OrderTactics.num_le_num (a := 1) (b := 3) (by omega))).eqTrans Prf.hyp0.eqSymm)
  · refine .orE Prf.hyp0 ?_ ?_
    · let Δ1 : List (Fm PTm n) := (r ≐ one) :: (r ≐ one ⋎ r ≐ two) :: Γ
      have hm : Δ1 ⊢[PRAAx] r * (r * r) ≐ one :=
        (congrMul Prf.hyp0 (congrMul Prf.hyp0 Prf.hyp0)).eqTrans
          ((congrMul (.eqRefl one) (one_mul one)).eqTrans (one_mul one))
      exact (congrAp2 remF hm (.eqRefl _)).eqTrans
        ((rem_eq_self_of_lt (OrderTactics.one_le_num (k := 3) (by omega))
          (OrderTactics.num_le_num (a := 2) (b := 3) (by omega))).eqTrans (Prf.hyp0 : Δ1 ⊢[PRAAx] _).eqSymm)
    · let Δ2 : List (Fm PTm n) := (r ≐ two) :: (r ≐ one ⋎ r ≐ two) :: Γ
      have hm : Δ2 ⊢[PRAAx] r * (r * r) ≐ num 3 * two + two := by
        refine (congrMul Prf.hyp0 (congrMul Prf.hyp0 Prf.hyp0)).eqTrans ?_
        apply deriveNat; ipra_simps; norm_num
      exact (div_mod_unique_at h3p.wk.wk hm (OrderTactics.num_le_num (a := 3) (b := 3) (by omega))).andE₂.eqTrans
        (Prf.hyp0 : Δ2 ⊢[PRAAx] _).eqSymm

/-- Every scalar weighted Frobenius-1 diagonal sum modulo `3` is symmetric in `(u, v)`. -/
theorem scalarFourCell_symm (a l N u v : PTm n) :
    Γ ⊢[PRAAx] scalarFourCell a l N u v ≐ scalarFourCell a l N v u := by
  have hat (a' l' u' v' i : PTm (n + 1)) {Δ : List (Fm PTm (n + 1))} :
      Δ ⊢[PRAAx] inst2 scalarFourCellBody i (pairT (pairT a' l') (pairT u' v')) ≐
        entry a' i * (pw (entry (entry l' i) u') (num 3) * entry (entry l' i) v') := by
    have ha := (fst_pair (Γ := Δ) (pairT a' l') (pairT u' v')).fstE
    have hl := (fst_pair (Γ := Δ) (pairT a' l') (pairT u' v')).sndE
    have hu := (snd_pair (Γ := Δ) (pairT a' l') (pairT u' v')).fstE
    have hv := (snd_pair (Γ := Δ) (pairT a' l') (pairT u' v')).sndE
    have hnum3 : Syn.subst ![i, pairT (pairT a' l') (pairT u' v')] (num 3 : PTm 2) = num 3 := by
      simp only [num, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    simp only [scalarFourCellBody, inst2, PTm.subst_mul, subst_entry, subst_pw_local,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, hnum3]
    exact congrMul (entry_congr ha (.eqRefl i))
      (congrMul (congrPw (entry_congr (entry_congr hl (.eqRefl i)) hu) (.eqRefl _))
        (entry_congr (entry_congr hl (.eqRefl i)) hv))
  let P : Fm PTm (n + 1) :=
    scalarFourCell (Syn.shift a) (Syn.shift l) (var 0) (Syn.shift u) (Syn.shift v) ≐
    scalarFourCell (Syn.shift a) (Syn.shift l) (var 0) (Syn.shift v) (Syn.shift u)
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · simp only [P, scalarFourCell, Fm.subst_eq, subst_ap2, subst_pairT,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, rem, num,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
      exact (congrAp2 remF (sum_zero _ _) (.eqRefl _)).eqTrans
        (congrAp2 remF (sum_zero _ _) (.eqRefl _)).eqSymm
    · simp only [P, scalarFourCell, Fm.subst_eq, subst_ap2, subst_pairT,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift, rem, num,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
      have h3p : Δ ⊢[PRAAx] (num 3 : PTm (n + 1)) ≐ succ (pred (num 3)) :=
        Common.pos_of_one_le (OrderTactics.one_le_num (k := 3) (by omega))
      have ih : Δ ⊢[PRAAx]
          rem (ap2 (sumF scalarFourCellBody) (var 0)
            (pairT (pairT (Syn.shift a) (Syn.shift l)) (pairT (Syn.shift u) (Syn.shift v)))) (num 3) ≐
          rem (ap2 (sumF scalarFourCellBody) (var 0)
            (pairT (pairT (Syn.shift a) (Syn.shift l)) (pairT (Syn.shift v) (Syn.shift u)))) (num 3) :=
        Prf.hyp1
      have hs1 := (sum_succ' (Γ := Δ) scalarFourCellBody (var 0) _).eqTrans
        (congrAdd (.eqRefl _) (hat (Syn.shift a) (Syn.shift l) (Syn.shift u) (Syn.shift v) (var 0)))
      have hs2 := (sum_succ' (Γ := Δ) scalarFourCellBody (var 0) _).eqTrans
        (congrAdd (.eqRefl _) (hat (Syn.shift a) (Syn.shift l) (Syn.shift v) (Syn.shift u) (var 0)))
      have hterm : Δ ⊢[PRAAx]
          rem (entry (Syn.shift a) (var 0) *
            (pw (entry (entry (Syn.shift l) (var 0)) (Syn.shift u)) (num 3) *
              entry (entry (Syn.shift l) (var 0)) (Syn.shift v))) (num 3) ≐
          rem (entry (Syn.shift a) (var 0) *
            (pw (entry (entry (Syn.shift l) (var 0)) (Syn.shift v)) (num 3) *
              entry (entry (Syn.shift l) (var 0)) (Syn.shift u))) (num 3) := by
        let ea := entry (Syn.shift a) (var 0)
        let eu := entry (entry (Syn.shift l) (var 0)) (Syn.shift u)
        let ev := entry (entry (Syn.shift l) (var 0)) (Syn.shift v)
        have hl := rem_mul_congr_both h3p (.eqRefl (rem ea (num 3)))
          (rem_mul_congr_both h3p (cube_rem_three eu) (.eqRefl (rem ev (num 3))))
        have hr := rem_mul_congr_both h3p (.eqRefl (rem ea (num 3)))
          (rem_mul_congr_both h3p (cube_rem_three ev) (.eqRefl (rem eu (num 3))))
        exact hl.eqTrans ((congrAp2 remF (congrMul (.eqRefl ea) (mul_comm eu ev)) (.eqRefl (num 3))).eqTrans hr.eqSymm)
      exact (congrAp2 remF hs1 (.eqRefl _)).eqTrans
        ((rem_add_congr h3p ih hterm).eqTrans (congrAp2 remF hs2 (.eqRefl _)).eqSymm)
  simpa only [P, scalarFourCell, Fm.subst_eq, subst_ap2, subst_pairT,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, rem, num,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using main

/-- **Extension vs Scalar Path Separation (Change 4 acceptance test)**:
the contracted extension cell in `𝔽_3[w]/(Φ_5)` produces the asymmetric entries `(1, 0)` at
`(1, 2)` and `(2, 1)`, whereas no scalar weighted Frobenius-1 diagonal sum modulo `3` can
reproduce them. -/
theorem extension_vs_scalar_path_separation (a l N : PTm n) :
    Γ ⊢[PRAAx] (extensionFourCell one two ≐ one ⋏ extensionFourCell two one ≐ zero) ⋏
      neg (scalarFourCell a l N one two ≐ extensionFourCell one two ⋏
           scalarFourCell a l N two one ≐ extensionFourCell two one) := by
  have hasym := extensionFourCell_asymmetric (Γ := Γ)
  refine .andI hasym (.impI ?_)
  let Δ : List (Fm PTm n) :=
    (scalarFourCell a l N one two ≐ extensionFourCell one two ⋏
     scalarFourCell a l N two one ≐ extensionFourCell two one) :: Γ
  have h1 : Δ ⊢[PRAAx] scalarFourCell a l N one two ≐ one :=
    (Prf.hyp0 : Δ ⊢[PRAAx] _).andE₁.eqTrans (hasym.wk : Δ ⊢[PRAAx] _).andE₁
  have h2 : Δ ⊢[PRAAx] scalarFourCell a l N two one ≐ zero :=
    (Prf.hyp0 : Δ ⊢[PRAAx] _).andE₂.eqTrans (hasym.wk : Δ ⊢[PRAAx] _).andE₂
  exact succ_ne_zero (h1.eqSymm.eqTrans ((scalarFourCell_symm a l N one two).eqTrans h2))

/-! ## Section 4: Embedded `Frontier.top_slot`, `Frontier.split_gap`, and Half-Unit `NetMajorant` -/

/-- Embedded iPRA counterpart of `Frontier.top_slot`: writing `k = ⌊(H + D - 1)/D⌋` and
`r = (H + D - 1) mod D` for `D ≥ 1` gives `H + (D - 1) = D · k + r` and `r < D`. -/
theorem frontier_top_slot (D H : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    let k := quo (H + monus D one) D
    let r := rem (H + monus D one) D
    Γ ⊢[PRAAx] H + monus D one ≐ D * k + r ⋏ lt r D :=
  .andI (div_mod_at (Common.pos_of_one_le hD)).andE₁
    (rem_lt_local (H + monus D one) D hD)

/-- Embedded iPRA counterpart of `Frontier.split_gap`: for `t ≥ 1`, `r, s < t`, and `G < F`,
the exact floor `⌊((F t + r) - (G t + s)) / t⌋` exceeds the split bound `F - (G + sg s)` by
`1` precisely when `0 < s ≤ r`, and by `0` otherwise. -/
theorem frontier_split_gap (F G r s t : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hr : Γ ⊢[PRAAx] lt r t)
    (hs : Γ ⊢[PRAAx] lt s t) (hGF : Γ ⊢[PRAAx] lt G F) :
    Γ ⊢[PRAAx] quo (monus (F * t + r) (G * t + s)) t ≐
      monus F (G + sg s) + sg s * eqb (monus s r) zero := by
  have ht_pos := Common.pos_of_one_le ht
  have hGF_eq : Γ ⊢[PRAAx] F ≐ G + succ (monus F (succ G)) :=
    (eq_add_of_le hGF).eqTrans ((succ_add G _).eqTrans (add_succ G _).eqSymm)
  have hF1 : Γ ⊢[PRAAx] le (succ G) F := hGF
  refine .orE (zero_or_succ s) ?_ ?_
  · let Δ0 : List (Fm PTm n) := (s ≐ zero) :: Γ
    have hs0 : Δ0 ⊢[PRAAx] s ≐ zero := Prf.hyp0
    have hsg0 : Δ0 ⊢[PRAAx] sg s ≐ zero :=
      (congrMonus (.eqRefl one) (congrMonus (.eqRefl one) hs0)).eqTrans sg_zero
    have hnum : Δ0 ⊢[PRAAx] monus (F * t + r) (G * t + s) ≐ t * monus F G + r := by
      have hG : Δ0 ⊢[PRAAx] G * t + s ≐ G * t := (congrAdd (.eqRefl _) hs0).eqTrans (add_zero _)
      have hF : Δ0 ⊢[PRAAx] F * t ≐ G * t + t * monus F G := by
        have e1 : Δ0 ⊢[PRAAx] F * t ≐ (G + monus F G) * t :=
          congrMul (eq_add_of_le (le_of_lt hGF.wk)) (.eqRefl t)
        exact e1.eqTrans (by ipra_ring)
      refine (congrMonus (congrAdd hF (.eqRefl r)) hG).eqTrans ?_
      have he : Δ0 ⊢[PRAAx] (G * t + t * monus F G) + r ≐ G * t + (t * monus F G + r) :=
        add_assoc (G * t) (t * monus F G) r
      exact (congrMonus he (.eqRefl _)).eqTrans (add_monus' (t * monus F G + r) (G * t))
    have hq := (div_mod_unique_at ht_pos.wk hnum hr.wk).andE₁
    have hR : Δ0 ⊢[PRAAx] monus F (G + sg s) + sg s * eqb (monus s r) zero ≐ monus F G :=
      (congrAdd (congrMonus (.eqRefl F) ((congrAdd (.eqRefl G) hsg0).eqTrans (add_zero G)))
        ((congrMul hsg0 (.eqRefl _)).eqTrans (zero_mul _))).eqTrans (add_zero _)
    exact hq.eqTrans hR.eqSymm
  · let Δ1 : List (Fm PTm n) := (s ≐ succ (pred s)) :: Γ
    have hsg1 : Δ1 ⊢[PRAAx] sg s ≐ one :=
      (congrMonus (.eqRefl one) (congrMonus (.eqRefl one) Prf.hyp0)).eqTrans (sg_succ _)
    refine .orE (le_total s r) ?_ ?_
    · let Δ1a : List (Fm PTm n) := le s r :: Δ1
      have hsr : Δ1a ⊢[PRAAx] le s r := Prf.hyp0
      have heqb1 : Δ1a ⊢[PRAAx] eqb (monus s r) zero ≐ one :=
        eqb_of_eq hsr
      have hnum : Δ1a ⊢[PRAAx] monus (F * t + r) (G * t + s) ≐ t * monus F G + monus r s := by
        have hF : Δ1a ⊢[PRAAx] F * t + r ≐ (G * t + s) + (t * monus F G + monus r s) := by
          have e1 : Δ1a ⊢[PRAAx] F * t ≐ (G + monus F G) * t :=
            congrMul (eq_add_of_le (le_of_lt hGF.wk.wk)) (.eqRefl t)
          have e2 := eq_add_of_le hsr
          exact (congrAdd e1 e2).eqTrans (by ipra_ring)
        exact (congrMonus hF (.eqRefl _)).eqTrans (add_monus' _ _)
      have hrem_lt : Δ1a ⊢[PRAAx] lt (monus r s) t :=
        lt_of_le_of_lt (Common.monus_le_self r s) hr.wk.wk
      have hq := (div_mod_unique_at ht_pos.wk.wk hnum hrem_lt).andE₁
      have hm_eq : Δ1a ⊢[PRAAx] monus F (G + one) + one ≐ monus F G := by
        have e1 : Δ1a ⊢[PRAAx] monus F G ≐ succ (monus F (succ G)) :=
          add_left_cancel (a := G) ((eq_add_of_le (le_of_lt hGF.wk.wk)).eqSymm.eqTrans hGF_eq.wk.wk)
        have e2 : Δ1a ⊢[PRAAx] G + one ≐ succ G := (add_succ G zero).eqTrans (congrSucc (add_zero G))
        exact ((congrAdd (congrMonus (.eqRefl F) e2) (.eqRefl one)).eqTrans
          ((add_succ _ zero).eqTrans (congrSucc (add_zero _)))).eqTrans e1.eqSymm
      have hR : Δ1a ⊢[PRAAx] monus F (G + sg s) + sg s * eqb (monus s r) zero ≐ monus F G :=
        (congrAdd (congrMonus (.eqRefl F) (congrAdd (.eqRefl G) hsg1.wk))
          ((congrMul hsg1.wk heqb1).eqTrans (one_mul one))).eqTrans hm_eq
      exact hq.eqTrans hR.eqSymm
    · let Δ1b : List (Fm PTm n) := le r s :: Δ1
      refine .orE (lt_or_eq_of_le (Prf.hyp0 : Δ1b ⊢[PRAAx] le r s)) ?_ ?_
      · let Δ1c : List (Fm PTm n) := lt r s :: Δ1b
        have hrs : Δ1c ⊢[PRAAx] lt r s := Prf.hyp0
        have heqb0 : Δ1c ⊢[PRAAx] eqb (monus s r) zero ≐ zero :=
          eqb_of_ne (.impI (lt_zero_absurd _ (le_congr (.eqRefl one) Prf.hyp0
            (Common.one_le_monus_of_lt r s hrs).wk)))
        have hF_succ : Δ1c ⊢[PRAAx] F ≐ succ G + monus F (succ G) := eq_add_of_le hF1.wk.wk.wk
        have hnum : Δ1c ⊢[PRAAx] monus (F * t + r) (G * t + s) ≐ t * monus F (succ G) + monus (t + r) s := by
          have hst : Δ1c ⊢[PRAAx] le s (t + r) := le_trans (le_of_lt hs.wk.wk.wk) (le_add_right t r)
          have hF : Δ1c ⊢[PRAAx] F * t + r ≐ (G * t + s) + (t * monus F (succ G) + monus (t + r) s) := by
            have e1 := congrMul hF_succ (.eqRefl t)
            have e2 := eq_add_of_le hst
            have m1 : Δ1c ⊢[PRAAx] (succ G + monus F (succ G)) * t + r ≐
                (G * t + t * monus F (succ G)) + (t + r) := by ipra_ring
            have m2 : Δ1c ⊢[PRAAx] (G * t + t * monus F (succ G)) + (s + monus (t + r) s) ≐
                (G * t + s) + (t * monus F (succ G) + monus (t + r) s) := by ipra_ring
            exact (congrAdd e1 (.eqRefl r)).eqTrans (m1.eqTrans
              ((congrAdd (.eqRefl (G * t + t * monus F (succ G))) e2).eqTrans m2))
          exact (congrMonus hF (.eqRefl _)).eqTrans (add_monus' _ _)
        have hrem_lt : Δ1c ⊢[PRAAx] lt (monus (t + r) s) t := by
          have hst : Δ1c ⊢[PRAAx] le s (t + r) := le_trans (le_of_lt hs.wk.wk.wk) (le_add_right t r)
          have he := eq_add_of_le hst
          ipra_le sl hrs with natEq he
        have hq := (div_mod_unique_at ht_pos.wk.wk.wk hnum hrem_lt).andE₁
        have eG : Δ1c ⊢[PRAAx] G + sg s ≐ succ G :=
          (congrAdd (.eqRefl G) hsg1.wk.wk).eqTrans ((add_succ G zero).eqTrans (congrSucc (add_zero G)))
        have hR : Δ1c ⊢[PRAAx] monus F (G + sg s) + sg s * eqb (monus s r) zero ≐ monus F (succ G) :=
          (congrAdd (congrMonus (.eqRefl F) eG)
            ((congrMul hsg1.wk.wk heqb0).eqTrans (mul_zero one))).eqTrans (add_zero _)
        exact hq.eqTrans hR.eqSymm
      · let Δ1d : List (Fm PTm n) := (r ≐ s) :: Δ1b
        have hrs_eq : Δ1d ⊢[PRAAx] r ≐ s := Prf.hyp0
        have heqb1 : Δ1d ⊢[PRAAx] eqb (monus s r) zero ≐ one :=
          eqb_of_eq ((congrMonus (.eqRefl s) hrs_eq).eqTrans (monus_self s))
        have hnum : Δ1d ⊢[PRAAx] monus (F * t + r) (G * t + s) ≐ t * monus F G + zero := by
          have hF : Δ1d ⊢[PRAAx] F * t + r ≐ (G * t + s) + (t * monus F G + zero) := by
            have e1 : Δ1d ⊢[PRAAx] F * t ≐ (G + monus F G) * t :=
              congrMul (eq_add_of_le (le_of_lt hGF.wk.wk.wk)) (.eqRefl t)
            exact (congrAdd e1 hrs_eq).eqTrans (by ipra_ring)
          exact (congrMonus hF (.eqRefl _)).eqTrans (add_monus' _ _)
        have hq := (div_mod_unique_at ht_pos.wk.wk.wk hnum ht.wk.wk.wk).andE₁
        have hm_eq : Δ1d ⊢[PRAAx] monus F (G + one) + one ≐ monus F G := by
          have e1 : Δ1d ⊢[PRAAx] monus F G ≐ succ (monus F (succ G)) :=
            add_left_cancel (a := G) ((eq_add_of_le (le_of_lt hGF.wk.wk.wk)).eqSymm.eqTrans hGF_eq.wk.wk.wk)
          have e2 : Δ1d ⊢[PRAAx] G + one ≐ succ G := (add_succ G zero).eqTrans (congrSucc (add_zero G))
          exact ((congrAdd (congrMonus (.eqRefl F) e2) (.eqRefl one)).eqTrans
            ((add_succ _ zero).eqTrans (congrSucc (add_zero _)))).eqTrans e1.eqSymm
        have hR : Δ1d ⊢[PRAAx] monus F (G + sg s) + sg s * eqb (monus s r) zero ≐ monus F G :=
          (congrAdd (congrMonus (.eqRefl F) (congrAdd (.eqRefl G) hsg1.wk.wk))
            ((congrMul hsg1.wk.wk heqb1).eqTrans (one_mul one))).eqTrans hm_eq
        exact hq.eqTrans hR.eqSymm

/-- **Half-Unit `NetMajorant` Acceptance Test (Change 2)**: for `A = 2 + 1/2`, `B = 1 + 1/2`,
the exact unsplit floor `⌊(A - B)⌋ = 1` meets threshold `1`, whereas the split estimate
`⌊A⌋ - ⌈B⌉ = 2 - 2 = 0` strictly fails `< 1`. -/
theorem half_unit_unsplit_accepts_split_rejects :
    Γ ⊢[PRAAx] le one (quo (monus (two * two + one) (one * two + one)) two) ⋏
      lt (monus two (one + sg one)) one := by
  have hgap := frontier_split_gap (Γ := Γ) two one one one two
    Common.one_le_two
    (OrderTactics.num_le_num (a := 2) (b := 2) (by omega))
    (OrderTactics.num_le_num (a := 2) (b := 2) (by omega))
    (OrderTactics.num_le_num (a := 2) (b := 2) (by omega))
  have h11 : Γ ⊢[PRAAx] (one : PTm n) + one ≐ two := (add_succ one zero).eqTrans (congrSucc (add_zero one))
  have hval : Γ ⊢[PRAAx] monus two (one + sg one) + sg one * eqb (monus one one) zero ≐ one := by
    have hsg1 : Γ ⊢[PRAAx] sg (one : PTm n) ≐ one := sg_succ zero
    have he1 : Γ ⊢[PRAAx] eqb (monus (one : PTm n) one) zero ≐ one := eqb_of_eq (monus_self one)
    have h0 : Γ ⊢[PRAAx] monus (two : PTm n) (one + one) ≐ zero :=
      (congrMonus (.eqRefl two) h11).eqTrans (monus_self two)
    exact (congrAdd (congrMonus (.eqRefl two) (congrAdd (.eqRefl one) hsg1))
      ((congrMul hsg1 he1).eqTrans (one_mul one))).eqTrans
      ((congrAdd h0 (.eqRefl one)).eqTrans (zero_add one))
  have hsplit : Γ ⊢[PRAAx] monus (two : PTm n) (one + sg one) ≐ zero :=
    (congrMonus (.eqRefl two) ((congrAdd (.eqRefl one) (sg_succ zero)).eqTrans h11)).eqTrans (monus_self two)
  exact .andI (le_congr (.eqRefl one) (hgap.eqTrans hval).eqSymm (le_refl one))
    (lt_congr hsplit.eqSymm (.eqRefl one) (le_refl one))

end LeanProofs.IPRA.Algebra.FiniteSeries.FourierFirstBlockAndSplitGap
