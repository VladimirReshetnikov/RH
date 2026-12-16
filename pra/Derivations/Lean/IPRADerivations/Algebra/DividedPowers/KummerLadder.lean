import IPRADerivations.Algebra.DividedPowers.IndeterminateFactor
import IPRADerivations.Algebra.DividedPowers.KummerHomogeneous

/-! # The binary Kummer ladder as terms

Polynomial jets `(B, V)` with `x_n = V / B` for the multiples `n` of the formal
point, built over the binary digits of `p` from the top. The state after step
`k` is `((B_n, V_n), (B_{n+1}, V_{n+1}))` for `n = ⌊p / 2^{K−k}⌋`. A digit `0`
sends `(n, n+1)` to `(2n, 2n+1)`, a digit `1` to `(2n+1, 2n+2)`:

* doubling: `(leading(B,V,B,V)², center(a,B,V,B,V))`;
* odd step from `(n, n+1)`: `(leading(B,V,D,U)², trailing(B,V,D,U)² / Y)`, the
  division by the variable `Y` being `lowerJet`.

The start is `((1, 0), (1, Y))` for `n = 0`, so leading zero digits are harmless:
both steps fix the pair `(0, 1)`. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- `b` if the digit is one, `a` if it is zero. -/
def pick (bit a b : PTm n) : PTm n := bit * b + monus one bit * a
omit [Coefficients] in
ipra_subst pick

omit [Coefficients] in
theorem pick_zero {bit : PTm n} (a b : PTm n) (h : Γ ⊢[PRAAx] bit ≐ zero) :
    Γ ⊢[PRAAx] pick bit a b ≐ a :=
  (congrAdd (congrMul h (.eqRefl _)) (congrMul ((congrMonus (.eqRefl one) h).eqTrans (monus_zero _))
    (.eqRefl _))).eqTrans (by ipra_ring)

omit [Coefficients] in
theorem pick_one {bit : PTm n} (a b : PTm n) (h : Γ ⊢[PRAAx] bit ≐ one) :
    Γ ⊢[PRAAx] pick bit a b ≐ b :=
  (congrAdd (congrMul h (.eqRefl _)) (congrMul ((congrMonus (.eqRefl one) h).eqTrans (monus_self _))
    (.eqRefl _))).eqTrans (by ipra_ring)

/-- `B D − V U`. -/
def leadingJet (q F R S N B V D U : PTm n) : PTm n :=
  jetAdd q F N (jetMul q F R S N B D) (jetScale q F N (pred q) (jetMul q F R S N V U))
omit [Coefficients] in
ipra_subst leadingJet [subst_jetAdd,subst_jetMul,subst_jetScale]

/-- `V D − U B`. -/
def trailingJet (q F R S N B V D U : PTm n) : PTm n :=
  jetAdd q F N (jetMul q F R S N V D) (jetScale q F N (pred q) (jetMul q F R S N U B))
omit [Coefficients] in
ipra_subst trailingJet [subst_jetAdd,subst_jetMul,subst_jetScale]

/-- `2 (V D + U B)(B D + V U) + A² (V D)(U B)`. -/
def centerJet (q F R S N A B V D U : PTm n) : PTm n :=
  jetAdd q F N
    (jetAdd q F N
      (jetMul q F R S N (jetAdd q F N (jetMul q F R S N V D) (jetMul q F R S N U B))
        (jetAdd q F N (jetMul q F R S N B D) (jetMul q F R S N V U)))
      (jetMul q F R S N (jetAdd q F N (jetMul q F R S N V D) (jetMul q F R S N U B))
        (jetAdd q F N (jetMul q F R S N B D) (jetMul q F R S N V U))))
    (jetMul q F R S N (jetMul q F R S N A A) (jetMul q F R S N (jetMul q F R S N V D) (jetMul q F R S N U B)))
omit [Coefficients] in
ipra_subst centerJet [subst_jetAdd,subst_jetMul]

/-- The doubled pair. -/
def doublePair (q F R S N A P : PTm n) : PTm n :=
  pairT (jetMul q F R S N (leadingJet q F R S N (fstT P) (sndT P) (fstT P) (sndT P))
      (leadingJet q F R S N (fstT P) (sndT P) (fstT P) (sndT P)))
    (centerJet q F R S N A (fstT P) (sndT P) (fstT P) (sndT P))
omit [Coefficients] in
ipra_subst doublePair [subst_jetMul,subst_leadingJet,subst_centerJet]

/-- The pair of `n + (n + 1)` from those of `n` and `n + 1`. -/
def oddPair (q F R S N P P' : PTm n) : PTm n :=
  pairT (jetMul q F R S N (leadingJet q F R S N (fstT P) (sndT P) (fstT P') (sndT P'))
      (leadingJet q F R S N (fstT P) (sndT P) (fstT P') (sndT P')))
    (lowerJet N (jetMul q F R S N (trailingJet q F R S N (fstT P) (sndT P) (fstT P') (sndT P'))
      (trailingJet q F R S N (fstT P) (sndT P) (fstT P') (sndT P'))))
omit [Coefficients] in
ipra_subst oddPair [subst_jetMul,subst_leadingJet,subst_trailingJet,subst_lowerJet]

/-- One step of the ladder on the state `(P_n, P_{n+1})` with digit `bit`. -/
def ladderStep (q F R S N A bit X : PTm n) : PTm n :=
  pick bit
    (pairT (doublePair q F R S N A (fstT X)) (oddPair q F R S N (fstT X) (sndT X)))
    (pairT (oddPair q F R S N (fstT X) (sndT X)) (doublePair q F R S N A (sndT X)))
omit [Coefficients] in
ipra_subst ladderStep [subst_pick,subst_doublePair,subst_oddPair]

/-- The digit of `p` used at step `k + 1` of a ladder of `K` steps. -/
def ladderDigit (p K k : PTm n) : PTm n := rem (quo p (pw two (monus K (succ k)))) two
omit [Coefficients] in
ipra_subst ladderDigit [rem,quo,pw]

omit [Coefficients] in
/-- A remainder modulo two is `0` or `1`. -/
theorem rem_two_cases (x : PTm n) : Γ ⊢[PRAAx] (rem x two ≐ zero) ⋎ (rem x two ≐ one) :=
  .orE (lt_or_eq_of_le (Common.le_of_lt_succ (div_mod_at (x := x) (y := two) (c := one) (.eqRefl _)).andE₂))
    (.orI₁ (le_antisymm (Common.le_of_lt_succ Prf.hyp0) (zero_le _))) (.orI₂ Prf.hyp0)

/-- The start `((1, 0), (1, Y))`. -/
def ladderStart (q F R S N : PTm n) : PTm n :=
  pairT (pairT (jetUnit q F R S N) (jetZero q F N)) (pairT (jetUnit q F R S N) (indeterminateJet q F R S N))
omit [Coefficients] in
ipra_subst ladderStart [subst_jetUnit,subst_jetZero,subst_indeterminateJet]

private def ladderData (q F R S N A p K : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT N (pairT A (pairT p K)))
omit [Coefficients] in
ipra_subst ladderData

private def firstState : PTm 1 :=
  let b := var 0
  ladderStart (fstT (fstT (fstT b))) (sndT (fstT (fstT b))) (fstT (sndT (fstT b))) (sndT (sndT (fstT b)))
    (fstT (sndT b))

private def nextState : PTm 3 :=
  let b := var 2
  let qF := fstT (fstT b)
  let RS := sndT (fstT b)
  let rest := sndT b
  ladderStep (fstT qF) (sndT qF) (fstT RS) (sndT RS) (fstT rest) (fstT (sndT rest))
    (ladderDigit (fstT (sndT (sndT rest))) (sndT (sndT (sndT rest))) (var 0)) (var 1)

/-- The state of the ladder for `p` after `k` of `K` steps. -/
def kummerLadder (q F R S N A p K k : PTm n) : PTm n :=
  ap2 (rec2 firstState nextState) k (ladderData q F R S N A p K)
omit [Coefficients] in
ipra_subst kummerLadder [subst_ap2,subst_ladderData]

theorem kummer_ladder_zero (q F R S N A p K : PTm n) :
    Γ ⊢[PRAAx] kummerLadder q F R S N A p K zero ≐ ladderStart q F R S N := by
  refine (rec2_zero firstState nextState _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 firstState (ladderData q F R S N A p K) ≐ _
  ipra_eval [inst1,firstState,ladderData,subst_ladderStart]

theorem kummer_ladder_succ (q F R S N A p K k : PTm n) :
    Γ ⊢[PRAAx] kummerLadder q F R S N A p K (succ k) ≐
      ladderStep q F R S N A (ladderDigit p K k) (kummerLadder q F R S N A p K k) := by
  refine (rec2_succ firstState nextState k _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 nextState k (kummerLadder q F R S N A p K k) (ladderData q F R S N A p K) ≐ _
  ipra_eval [nextState,ladderData,subst_ladderStep,subst_ladderDigit]

section Values
open LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer (leading trailing center)
variable [ModularCoefficients] (c : TableContext Γ)

theorem of_jet_leading (B V D U : PTm n) :
    ofJet c (leadingJet c.q c.F c.R c.S c.N B V D U) =
      leading (ofJet c B) (ofJet c V) (ofJet c D) (ofJet c U) := by
  unfold leadingJet leading
  rw [of_jet_add, of_jet_mul, of_jet_neg, of_jet_mul]; ring

theorem of_jet_trailing (B V D U : PTm n) :
    ofJet c (trailingJet c.q c.F c.R c.S c.N B V D U) =
      trailing (ofJet c B) (ofJet c V) (ofJet c D) (ofJet c U) := by
  unfold trailingJet trailing
  rw [of_jet_add, of_jet_mul, of_jet_neg, of_jet_mul]; ring

theorem of_jet_center (A B V D U : PTm n) :
    ofJet c (centerJet c.q c.F c.R c.S c.N A B V D U) =
      center (ofJet c A) (ofJet c B) (ofJet c V) (ofJet c D) (ofJet c U) := by
  unfold centerJet center
  simp only [of_jet_add, of_jet_mul]; ring

end Values

#print axioms pick_zero
#print axioms kummer_ladder_zero
#print axioms kummer_ladder_succ
#print axioms of_jet_center

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
