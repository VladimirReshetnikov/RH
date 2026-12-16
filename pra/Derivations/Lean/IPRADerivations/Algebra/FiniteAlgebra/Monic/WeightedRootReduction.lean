import IPRADerivations.Algebra.FiniteAlgebra.Monic.DivisionReduction
import IPRADerivations.Algebra.PolynomialWords.WeightedBinomial
import IPRADerivations.Algebra.PolynomialWords.PolyMonomial
import IPRADerivations.Foundations.DivisionBounds

/-! # Reducing the relation `x^F = c·u` modulo a divisor of the modulus

The relation code `weightedRoot q c u` is the single digit `−c·u mod q`.
Reducing its digits modulo `p ∣ q` gives the single digit `−c·u mod p`,
which is `weightedRoot p c u`. So the reduction of the monic algebra of
`x^F = c·u` at modulus `q` is the monic algebra of the same relation at
modulus `p`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)
open LeanProofs.IPRA.Foundations.DivisionBounds (rem_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Both `q − (x mod q)` and `p − (x mod p)` are `−x` modulo `p ∣ q`. -/
theorem opposite_residue (q p x M : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
    (factor : Γ ⊢[PRAAx] q ≐ p * M) :
    Γ ⊢[PRAAx] rem (rem (monus q (rem x q)) q) p ≐ rem (monus p (rem x p)) p := by
  have hP := Common.pos_of_one_le hp
  have hQ := Common.pos_of_one_le hq
  have hM : Γ ⊢[PRAAx] le one M := by
    refine .orE (zero_or_succ M) ?_ (Common.one_le_of_pos Prf.hyp0)
    exact lt_zero_absurd _ (le_congr (.eqRefl _) (factor.wk.eqTrans
      ((congrMul (.eqRefl p) Prf.hyp0).eqTrans (mul_zero p))) hq.wk)
  let A := monus q (rem x q)
  let B := monus p (rem x p)
  have xq : Γ ⊢[PRAAx] le (rem x q) q := le_of_lt (rem_lt x q hq)
  have xp : Γ ⊢[PRAAx] le (rem x p) p := le_of_lt (rem_lt x p hp)
  have sumA : Γ ⊢[PRAAx] A + rem x q ≐ q := (add_comm _ _).eqTrans (eq_add_of_le xq).eqSymm
  have sumB : Γ ⊢[PRAAx] B + rem x p ≐ p := (add_comm _ _).eqTrans (eq_add_of_le xp).eqSymm
  have same : Γ ⊢[PRAAx] rem (rem x q) p ≐ rem (rem x p) p :=
    (Division.rem_rem_of_mul hP hQ factor).eqTrans (Division.rem_idempotent hP).eqSymm
  have zeroB : Γ ⊢[PRAAx] rem (B + rem x p) p ≐ rem zero p :=
    (congrAp2 remF sumB (.eqRefl _)).eqTrans
      ((div_mod_unique_at (x := p) (q := one) (r := zero) hP
        (((mul_comm _ _).eqTrans (one_mul p)).eqSymm.eqTrans (add_zero _).eqSymm) hp).andE₂.eqTrans (rem_zero p).eqSymm)
  have step1 : Γ ⊢[PRAAx] rem A p ≐ rem (A + (B + rem x p)) p :=
    (congrAp2 remF (add_zero A).eqSymm (.eqRefl _)).eqTrans
      (LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate.rem_add_congr hP (.eqRefl _) zeroB.eqSymm)
  have regroup : Γ ⊢[PRAAx] A + (B + rem x p) ≐ (A + rem x p) + B := by
    apply deriveNat; ipra_simps; ring
  have step2 : Γ ⊢[PRAAx] rem ((A + rem x p) + B) p ≐ rem ((A + rem x q) + B) p :=
    LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate.rem_add_congr hP (LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate.rem_add_congr hP (.eqRefl _) same.eqSymm) (.eqRefl _)
  have qB : Γ ⊢[PRAAx] (A + rem x q) + B ≐ B + p * M :=
    (congrAdd sumA (.eqRefl B)).eqTrans ((add_comm _ _).eqTrans (congrAdd (.eqRefl B) factor))
  have step3 : Γ ⊢[PRAAx] rem ((A + rem x q) + B) p ≐ rem B p :=
    (congrAp2 remF qB (.eqRefl _)).eqTrans (Division.div_mod_add_mul (x := B) (k := M) hP).andE₂
  exact (Division.rem_rem_of_mul hP hQ factor).eqTrans
    (step1.eqTrans ((congrAp2 remF regroup (.eqRefl _)).eqTrans (step2.eqTrans step3)))

/-- The digits of a single-digit word: the word itself at index zero, zero above. -/
theorem single_digit (p w l : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hw : Γ ⊢[PRAAx] lt w p) :
    Γ ⊢[PRAAx] (l ≐ zero ⟶ coef p w l ≐ w) ⋏ (le one l ⟶ coef p w l ≐ zero) := by
  have hP := Common.pos_of_one_le hp
  have w1 : Γ ⊢[PRAAx] lt w (pw p one) := lt_congr (.eqRefl _) (pw_one p).eqSymm hw
  refine .andI (.impI ?_) (.impI (coef_high_zero hp.wk w1.wk Prf.hyp0))
  have q1 : ((l ≐ zero) :: Γ) ⊢[PRAAx] quo w (pw p l) ≐ w :=
    (congrAp2 quoF (.eqRefl w) ((congrAp2 powF Prf.hyp0 (.eqRefl p)).eqTrans (pw_zero p))).eqTrans
      (Division.quo_eq_mul (c := zero) (.eqRefl _) (one_mul w).eqSymm)
  exact (congrAp2 remF q1 (.eqRefl _)).eqTrans (Division.div_mod_of_lt hP.wk hw.wk).andE₂

/-- One digit of the reduced relation. -/
theorem weighted_digit (q p F c u M l : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
    (factor : Γ ⊢[PRAAx] q ≐ p * M) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] coef p (residueRelation q p F (weightedRoot q c u)) l ≐ coef p (weightedRoot p c u) l := by
  have Wq : Γ ⊢[PRAAx] lt (weightedRoot q c u) q := rem_lt _ q hq
  have Wp : Γ ⊢[PRAAx] lt (weightedRoot p c u) p := rem_lt _ p hp
  have dq := single_digit q (weightedRoot q c u) l hq Wq
  have dp := single_digit p (weightedRoot p c u) l hp Wp
  refine (residue_relation_at q p F _ l hp hl).eqTrans ?_
  refine .orE (zero_or_succ l) ?_ ?_
  · exact (congrAp2 remF (dq.andE₁.wk.impE Prf.hyp0) (.eqRefl _)).eqTrans
      ((opposite_residue q p (c*u) M hp.wk hq.wk factor.wk).eqTrans (dp.andE₁.wk.impE Prf.hyp0).eqSymm)
  · have l1 : ((l ≐ succ (pred l)) :: Γ) ⊢[PRAAx] le one l := Common.one_le_of_pos Prf.hyp0
    exact (congrAp2 remF (dq.andE₂.wk.impE l1) (.eqRefl _)).eqTrans
      ((rem_zero _).eqTrans (dp.andE₂.wk.impE l1).eqSymm)

/-- Reducing the relation `x^F = c·u` from modulus `q` to a divisor `p`. -/
theorem residue_weighted_root (q p F c u M : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
    (hF : Γ ⊢[PRAAx] le one F) (factor : Γ ⊢[PRAAx] q ≐ p * M) :
    Γ ⊢[PRAAx] residueRelation q p F (weightedRoot q c u) ≐ weightedRoot p c u := by
  refine word_ext hp (residue_relation_lt q p F _ hp) (weighted_root_lt p c F u hp hF) ?_
  have f' : Γ.map Fm.shift ⊢[PRAAx] Syn.shift q ≐ Syn.shift p * Syn.shift M := by
    simpa only [Syn.shift, LeanProofs.IPRA.PTm.subst_mul] using Order.shift_eq factor
  have h := weighted_digit (Γ := lt (var 0) (Syn.shift F) :: Γ.map Fm.shift)
    (Syn.shift q) (Syn.shift p) (Syn.shift F) (Syn.shift c) (Syn.shift u) (Syn.shift M) (var 0)
    (Order.shift_one_le hp).wk (Order.shift_one_le hq).wk f'.wk Prf.hyp0
  simpa only [Syn.shift, subst_residueRelation, LeanProofs.IPRA.Algebra.PolynomialWords.subst_weightedRoot]
    using h

#print axioms weighted_digit
#print axioms opposite_residue
#print axioms single_digit
#print axioms residue_weighted_root

end LeanProofs.IPRA.Algebra.FiniteAlgebra
