import IPRADerivations.Algebra.DividedPowers.KummerLadderConstant
import IPRADerivations.Algebra.DividedPowers.FormalKummer
import IPRADerivations.Algebra.DividedPowers.FormalPointLead

/-! # Inputs of the evaluation invariant along the Kummer ladder

* `xOf m`: the first coordinate of `[m]P`, with `xOf 0 = 0` (`xof_zero`,
  `xof_succ`).
* `ladder_index_succ`: the index of the ladder after step `k + 1` is twice the
  index after step `k` plus the digit, for `k < K`.
* `formal_x_square`: `U = T² w` with `w` a unit (row two of `U` is the unit).
* `odd_lower`: `Y · W = trailing²` for the numerator `W` of an odd step. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients TableRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The first coordinate of `[m]P`: `0` for `m = 0`. -/
def xOf (q F R S d a m : PTm n) : PTm n :=
  pick (monus one (monus one m)) (jetZero q F (succ d)) (fstT (formalMultiple q F R S d a (pred m)))
omit [Coefficients] in
ipra_subst xOf [subst_pick,subst_jetZero,subst_formalMultiple]

theorem xof_zero (q F R S d a : PTm n) :
    Γ ⊢[PRAAx] xOf q F R S d a zero ≐ jetZero q F (succ d) :=
  pick_zero _ _ ((congrMonus (.eqRefl one) (monus_zero one)).eqTrans (monus_self one))

theorem xof_succ (q F R S d a s : PTm n) :
    Γ ⊢[PRAAx] xOf q F R S d a (succ s) ≐ fstT (formalMultiple q F R S d a s) := by
  have m0 : Γ ⊢[PRAAx] monus one (succ s) ≐ zero :=
    (congrMonus (.eqRefl one) (show Γ ⊢[PRAAx] succ s ≐ one + s by ipra_ring)).eqTrans (monus_add one s)
  refine (pick_one _ _ ((congrMonus (.eqRefl one) m0).eqTrans (monus_zero one))).eqTrans ?_
  ipra_rw [pred_succ s] using [subst_formalMultiple]

omit [Coefficients] in
/-- `⌊p / 2^(K−k−1)⌋ = 2 ⌊p / 2^(K−k)⌋ + digit` for `k < K`. -/
theorem ladder_index_succ (p K k : PTm n) (hk : Γ ⊢[PRAAx] lt k K) :
    Γ ⊢[PRAAx] quo p (pw two (monus K (succ k))) ≐
      quo p (pw two (monus K k)) + quo p (pw two (monus K k)) + ladderDigit p K k := by
  let e := monus K (succ k)
  have hK := eq_add_of_le hk
  have me : Γ ⊢[PRAAx] monus K k ≐ succ e :=
    (congrMonus hK (.eqRefl k)).eqTrans ((congrMonus (show Γ ⊢[PRAAx] succ k + e ≐ k + succ e by ipra_ring)
      (.eqRefl k)).eqTrans (add_monus' _ _))
  have pos : Γ ⊢[PRAAx] pw two e ≐ succ (pred (pw two e)) :=
    Common.pos_of_one_le (pw_one_le Common.one_le_two e)
  have two1 : Γ ⊢[PRAAx] two ≐ succ one := .eqRefl _
  have split := Division.div_mod_mul (Γ := Γ) (x := p) (d := pw two e) (e := two) pos two1
  have q2 : Γ ⊢[PRAAx] quo p (pw two (monus K k)) ≐ quo (quo p (pw two e)) two :=
    (congrAp2 quoF (.eqRefl _) ((congrAp2 powF me (.eqRefl _)).eqTrans (pw_succ two e))).eqTrans split.andE₁
  have dm := (div_mod_at (Γ := Γ) (x := quo p (pw two e)) (y := two) (c := one) two1).andE₁
  refine dm.eqTrans ?_
  refine Prf.eqTrans ?_ (congrAdd (congrAdd q2.eqSymm q2.eqSymm) (.eqRefl _))
  change Γ ⊢[PRAAx] two * quo (quo p (pw two e)) two + rem (quo p (pw two e)) two ≐
    quo (quo p (pw two e)) two + quo (quo p (pw two e)) two + rem (quo p (pw two e)) two
  ipra_ring

section Jets
variable [ModularCoefficients]

/-- `U = T² w` with `w` a unit: row two of the formal first coordinate is the unit. -/
theorem formal_x_square (c : TableContext Γ) (a : PTm n) (h2 : Γ ⊢[PRAAx] lt two (succ c.N)) :
    let b := atLength c (succ c.N)
    let T := ofJet b (indeterminateJet c.q c.F c.R c.S (succ c.N))
    let U := ofJet b (cubicIteration c.q c.F c.R c.S c.N a c.N)
    ∃ w : Jet b, U = T * T * w ∧ IsUnit w := by
  intro b T U
  have pos := table_modulus_pos c
  have hb : Γ ⊢[PRAAx] le one (succ c.N) := Common.one_le_succ c.N
  let Uj := cubicIteration c.q c.F c.R c.S c.N a c.N
  have h0 : Γ ⊢[PRAAx] entry Uj zero ≐ coeffZero c.q c.F := cubic_iteration_initial _ _ _ _ _ _ _ pos
  have h1N : Γ ⊢[PRAAx] lt one (succ c.N) := le_trans (le_succ_self two) h2
  have h1 : Γ ⊢[PRAAx] entry (lowerJet (succ c.N) Uj) zero ≐ coeffZero c.q c.F :=
    (lower_jet_at _ _ _ (Common.lt_succ_of_le (zero_le _))).eqTrans
      (jet_vanish_at _ _ _ _ _ _ (cubic_iteration_order _ _ _ _ _ _ _ pos) h1N (le_refl two))
  have f1 := indeterminate_factor b Uj h0
  have f2 := indeterminate_factor b (lowerJet (succ c.N) Uj) h1
  have lead : Γ ⊢[PRAAx] entry (lowerJet (succ c.N) (lowerJet (succ c.N) Uj)) zero ≐ coeffUnit c.q c.F c.R c.S :=
    (lower_jet_at _ _ _ (Common.lt_succ_of_le (zero_le _))).eqTrans
      ((lower_jet_at _ _ _ h1N).eqTrans (formal_x_lead c a h2))
  have inv := inverse_unit b _ hb lead
  refine ⟨ofJet b (lowerJet (succ c.N) (lowerJet (succ c.N) Uj)), ?_, IsUnit.of_mul_eq_one _
    ((_root_.mul_comm _ _).trans inv)⟩
  change ofJet b Uj = _
  rw [f1, f2]; ring

/-- The numerator `W` of an odd step satisfies `Y · W = trailing²`. -/
theorem odd_lower (c : TableContext Γ) (P P' : PTm n) (hN : Γ ⊢[PRAAx] le two c.N)
    (hV : Γ ⊢[PRAAx] entry (sndT P) zero ≐ coeffZero c.q c.F)
    (hV' : Γ ⊢[PRAAx] entry (sndT P') zero ≐ coeffZero c.q c.F) :
    ofJet c (indeterminateJet c.q c.F c.R c.S c.N) * ofJet c (sndT (oddPair c.q c.F c.R c.S c.N P P')) =
      ofJet c (jetMul c.q c.F c.R c.S c.N
        (trailingJet c.q c.F c.R c.S c.N (fstT P) (sndT P) (fstT P') (sndT P'))
        (trailingJet c.q c.F c.R c.S c.N (fstT P) (sndT P) (fstT P') (sndT P'))) := by
  have tr0 := trailing_at_zero c.q c.F c.R c.S c.N (B := fstT P) (D := fstT P') c.hq hN hV hV'
  have h0 := mul_zero_left' c.q c.F c.R c.S c.N (B := trailingJet c.q c.F c.R c.S c.N (fstT P) (sndT P)
    (fstT P') (sndT P')) c.hq hN tr0
  have e : ofJet c (sndT (oddPair c.q c.F c.R c.S c.N P P')) = ofJet c (lowerJet c.N (jetMul c.q c.F c.R c.S c.N
      (trailingJet c.q c.F c.R c.S c.N (fstT P) (sndT P) (fstT P') (sndT P'))
      (trailingJet c.q c.F c.R c.S c.N (fstT P) (sndT P) (fstT P') (sndT P')))) :=
    of_jet_congr c (snd_pair _ _)
  rw [e, indeterminate_factor c _ h0, _root_.mul_comm]

end Jets

#print axioms xof_zero
#print axioms xof_succ
#print axioms ladder_index_succ
#print axioms formal_x_square
#print axioms odd_lower

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
