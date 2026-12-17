import IPRADerivations.Algebra.FiniteSeries.TowerSeparable
import IPRADerivations.Algebra.FiniteSeries.HenselIdempotentsAndTowers

/-! # Separability of a monic polynomial from a certificate on numbers

`derivativeSequence L A` is the coefficient sequence of the formal derivative
of the polynomial with coefficient sequence `A`.

* `packed_deriv_as_eval`: the evaluation of the formal derivative
  (`packedDeriv`) is the evaluation of that sequence.
* `separable_of_certificate`: let `f₀` be monic of degree `a` with coefficient
  sequence `A`, and let `s`, `t` be sequences of numbers with

    `f₀′ · s ≡ f₀ · t + 1` modulo `p`,

  coefficient by coefficient (products by `scalarPolyMul`). Then
  `f₀′(y) · s(y) = 1` in the residue field `k = (ℤ/p)[y]/(f₀)`.

The conclusion is the hypothesis of `tower_root_separable` and
`tower_inclusion_separable`; with it the root lift and the embedding of
`E = (ℤ/q)[w]/(f₀)` into the tower packet depend on facts about numbers only. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)
open MonicCoefficients (monic_unit_action monic_eval_basis)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (basis_at)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The coefficient `(i + 1)·A_{i+1}` of the formal derivative. -/
def derivativeBody : PTm 2 := succ (var 0) * entry (var 1) (succ (var 0))

/-- The coefficient sequence of the formal derivative, of length `L`. -/
def derivativeSequence (L A : PTm n) := sequence derivativeBody L A
ipra_subst derivativeSequence [subst_sequence]

theorem derivative_sequence_at (L A i : PTm n) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] entry (derivativeSequence L A) i ≐ succ i * entry A (succ i) :=
  (sequence_decode derivativeBody hi).eqTrans (by ipra_eval [derivativeBody,subst_entry])

variable [Coefficients] [ModularCoefficients]

/-- The evaluation of the formal derivative is the evaluation of the derivative sequence. -/
theorem packed_deriv_as_eval (q J r s X M L A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hML : Γ ⊢[PRAAx] le M L) :
    Γ ⊢[PRAAx] packedDeriv q J r s X (succ M) A ≐ packedEval q J r s X M (derivativeSequence L A) := by
  have himp : Γ ⊢[PRAAx] le M L ⟶
      packedDeriv q J r s X (succ M) A ≐ packedEval q J r s X M (derivativeSequence L A) := by
    ipra_induct M using [subst_packedDeriv,subst_packedEval,subst_derivativeSequence]
    · ipra_enter [_h0] with [hq] using [subst_packedDeriv,subst_packedEval,subst_derivativeSequence]
      refine (packed_deriv_succ q J r s X zero A).eqTrans ?_
      refine (sum_congr q J (packed_deriv_zero q J r s X A)
        ((scale_scalar_congr q J _ (zero_mul _)).eqTrans (coeff_scale_zero q J _ hq))).eqTrans ?_
      exact (empty_add_empty q J).eqTrans
        (coeff_sum_zero packedEvalTerm q J (crossData q J r s X (derivativeSequence L A) zero)).eqSymm
    · ipra_step [ih] with [hq] using [subst_packedDeriv,subst_packedEval,subst_derivativeSequence]
      ipra_scope m sh Δ shifting [q, J, r, s, X, L, A]
      ipra_enter [hm] with [ih,hq] using [subst_packedDeriv,subst_packedEval,subst_derivativeSequence]
      have hprev := ih.impE (le_trans (le_succ_self m) hm)
      refine (packed_deriv_succ q' J' r' s' X' (succ m) A').eqTrans ?_
      refine Prf.eqTrans ?_ (coeff_sum_succ packedEvalTerm q' J' m
        (crossData q' J' r' s' X' (derivativeSequence L' A') zero)).eqSymm
      refine sum_congr q' J' hprev ?_
      refine Prf.eqTrans ?_ (monic_eval_term q' J' r' s' X' (derivativeSequence L' A') m).eqSymm
      refine (scale_scalar_congr q' J' _ (derivative_sequence_at L' A' m hm).eqSymm).eqTrans ?_
      exact scalar_right_congr q' J' _ (coeff_power_congr q' J' r' s' (.eqRefl X') (pred_succ m))
  exact himp.impE hML

variable [MonicCoefficients] [CoordinateCoefficients]

/-- If `G ≡ P + 1` modulo `p`, coefficient by coefficient below `L`, then
`G(X) = P(X) + 1` at every element of every monic packet of modulus `p`. -/
theorem packed_eval_certificate (p G r T X L G0 P1 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hG : Γ ⊢[PRAAx] le one G) (hr : Γ ⊢[PRAAx] lt r (pw p G))
    (hL : Γ ⊢[PRAAx] lt zero L)
    (cert : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      rem (entry (Syn.shift G0) (var 0)) (Syn.shift p) ≐
        rem (entry (Syn.shift P1) (var 0) + eqb (var 0) zero) (Syn.shift p))) :
    Γ ⊢[PRAAx] packedEval p G r T X L G0 ≐
      coeffAdd p G (packedEval p G r T X L P1) (coeffUnit p G r T) := by
  have pos := le_trans Common.one_le_two hp
  have e1 : Γ ⊢[PRAAx] packedEval p G r T X L G0 ≐
      packedEval p G r T X L (coeffAdd p L P1 (basis p L zero)) := by
    refine packed_eval_entries p G r T X L G0 _ pos ?_
    rw [CoordinateCoefficients.coordinate_add]
    ipra_enter [hk] with [hp] using [subst_sumVector,subst_basis]
    have c := cert.allOpen.wk.impE hk
    have hM := Common.pos_of_one_le (le_trans Common.one_le_two hp)
    refine c.eqTrans (Prf.eqSymm ?_)
    refine (congrAp2 remF (sum_vector_at _ _ _ _ _ hk) (.eqRefl _)).eqTrans ?_
    exact (Division.rem_idempotent hM).eqTrans
      (congrAp2 remF (congrAdd (.eqRefl _) (basis_at _ _ _ _ hp hk)) (.eqRefl _))
  refine e1.eqTrans ((monic_eval_add p G r T X L P1 (basis p L zero) pos).eqTrans ?_)
  exact sum_congr p G (.eqRefl _)
    ((monic_eval_basis p G r T X L zero hp hG hr hL).eqTrans (coeff_power_zero p G r T X))

/-- A Bézout certificate modulo `p` for `f₀` and `f₀′` gives the inverse of `f₀′(y)` in
the residue field `(ℤ/p)[y]/(f₀)`. -/
theorem separable_of_certificate (p q a N A T s t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q)
    (ha : Γ ⊢[PRAAx] le two a) (size : Γ ⊢[PRAAx] lt (succ a) N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0))))
    (cert : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (a + a)) ⟶
      rem (entry (Syn.shift (scalarPolyMul a a (derivativeSequence a A) s)) (var 0)) (Syn.shift p) ≐
        rem (entry (Syn.shift (scalarPolyMul (succ a) (pred a) A t)) (var 0) + eqb (var 0) zero)
          (Syn.shift p))) :
    let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
    Γ ⊢[PRAAx] coeffMul p a r T (packedDeriv p a r T (basis p a one) (succ a) A)
      (packedEval p a r T (basis p a one) a s) ≐ coeffUnit p a r T := by
  intro r
  have pos := le_trans Common.one_le_two hp
  have ha1 := le_trans Common.one_le_two ha
  have hr : Γ ⊢[PRAAx] lt r (pw p a) := generator_relation_lt p a _ pos
  have haN : Γ ⊢[PRAAx] lt a N := lt_of_le_of_lt (le_succ_self a) size
  have hAp := scalar_image_vanish p q a N A a pos hq hd high
  have topp := scalar_image_top p q a r T N A a hp hq hd ha1 hr haN lead
  let y := basis p a one
  let fy := packedEval p a r T y (succ a) A
  -- `f₀(y) = 0` in the residue field
  have nil : Γ ⊢[PRAAx] coeffPower p a r T fy one ≐ coeffZero p a :=
    (coeff_power_congr p a r T
      (tower_eval_scalar p a r T y N A a hp ha1 hr hAp haN).eqSymm (.eqRefl one)).eqTrans
      (monic_substitution p a N A one a T (coeffZero p a) hp ha (one_mul a) size hAp topp
        (Coefficients.scalar_zero_vec p a one))
  have pow1 : Γ ⊢[PRAAx] coeffPower p a r T fy one ≐ fy :=
    (coeff_power_succ p a r T fy zero).eqTrans
      ((mul_pair_congr p a r T (coeff_power_zero p a r T fy) (.eqRefl fy)).eqTrans
        ((monic_unit_action p a r T fy hp ha1 hr).eqTrans (monic_eval_reduced p a r T y (succ a) A pos)))
  have hW : Γ ⊢[PRAAx] fy ≐ coeffZero p a := pow1.eqSymm.eqTrans nil
  -- lengths
  have len : Γ ⊢[PRAAx] succ a + pred a ≐ a + a :=
    (congrAdd (.eqRefl (succ a)) (.eqRefl (pred a))).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] succ a + pred a ≐ a + succ (pred a)).eqTrans
        (congrAdd (.eqRefl a) (Common.pos_of_one_le ha1).eqSymm))
  have hL : Γ ⊢[PRAAx] lt zero (a + a) := le_trans ha1 (le_add_right a a)
  -- the certificate, evaluated at `y`
  have ev := packed_eval_certificate p a r T y (a + a)
    (scalarPolyMul a a (derivativeSequence a A) s) (scalarPolyMul (succ a) (pred a) A t) hp ha1 hr hL cert
  have prodG := packed_eval_scalarPolyMul p a r T y a a (derivativeSequence a A) s hp ha1 hr
  have prodP := (packed_eval_length_congr p a r T y (scalarPolyMul (succ a) (pred a) A t) len).eqSymm.eqTrans
    (packed_eval_scalarPolyMul p a r T y (succ a) (pred a) A t hp ha1 hr)
  have zeroP : Γ ⊢[PRAAx] packedEval p a r T y (a + a) (scalarPolyMul (succ a) (pred a) A t) ≐ coeffZero p a :=
    prodP.eqTrans ((mul_pair_congr p a r T hW (.eqRefl _)).eqTrans
      (Coefficients.empty_left_product p a r T _))
  have unitRed : Γ ⊢[PRAAx] coeffScale p a one (coeffUnit p a r T) ≐ coeffUnit p a r T :=
    (scalar_right_congr p a one (MonicCoefficients.unit_basis p a r T hp ha1 hr)).eqTrans
      ((scale_one_basis p a r T hp ha1 hr).eqTrans (MonicCoefficients.unit_basis p a r T hp ha1 hr).eqSymm)
  refine (mul_pair_congr p a r T (packed_deriv_as_eval p a r T y a a A pos (le_refl a)) (.eqRefl _)).eqTrans ?_
  refine prodG.eqSymm.eqTrans (ev.eqTrans ?_)
  exact (sum_congr p a zeroP (.eqRefl _)).eqTrans (coeff_zero_add_of_red p a _ pos unitRed)

variable [PackedMonicCoefficients]

/-- The exact root of `f₀` in the tower packet with a scalar unit, with separability given
by a Bézout certificate modulo `p`. -/
theorem tower_root_certificate (p k F N A D E a S T u v S₂ s t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (huv : Γ ⊢[PRAAx] rem (u * v) (pw p k) ≐ one)
    (cert : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (a + a)) ⟶
      rem (entry (Syn.shift (scalarPolyMul a a (derivativeSequence a A) s)) (var 0)) (Syn.shift p) ≐
        rem (entry (Syn.shift (scalarPolyMul (succ a) (pred a) A t)) (var 0) + eqb (var 0) zero)
          (Syn.shift p))) :
    let q := pw p k
    let U0 := coeffScale q F u (basis q F zero)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let Y := basis q F one
    let X := packedEval q F R S Y (succ a) A
    let u0 := packedEval q F R S Y a s
    let b0 := towerCofactor p q F R S S₂ N A a one E a (coeffScale q F v (basis q F zero))
      (coeffSub q F (coeffUnit q F R S) (coeffMul q F R S (packedDeriv q F R S Y (succ a) A) u0))
    let W := newtonRoot q F R S (succ a) A Y u0 (D * k)
    let U := newtonInv q F R S (succ a) A Y u0 (D * k)
    let C := newtonWitC q F R S (succ a) A X Y u0 (coeffUnit q F R S) b0 (D * k)
    Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0 ⋏
      coeffScale q F one W ≐ W ⋏
      packedEval q F R S W (succ a) A ≐ coeffZero q F ⋏
      coeffMul q F R S (packedDeriv q F R S W (succ a) A) U ≐ coeffUnit q F R S ⋏
      W ≐ coeffAdd q F Y (coeffMul q F R S X C) := by
  have posp := le_trans Common.one_le_two hp
  have hd : Γ ⊢[PRAAx] dvd p (pw p k) :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one (pw p k) := pw_one_le posp k
  have hFa : Γ ⊢[PRAAx] a + E * a ≐ F :=
    (by ipra_ring : Γ ⊢[PRAAx] a + E * a ≐ (one + E) * a).eqTrans ((congrMul hIE (.eqRefl a)).eqTrans hFD)
  have sizeA : Γ ⊢[PRAAx] lt (succ a) N :=
    lt_of_le_of_lt (le_congr (.eqRefl _)
      ((by ipra_ring : Γ ⊢[PRAAx] succ a + E * a ≐ succ (a + E * a)).eqTrans (congrSucc hFa))
      (le_add_right (succ a) (E * a))) size
  exact tower_root_separable p k F N A D E a S T u v S₂ s hp hk hF hFD size ha hIE haN lead high huv
    (separable_of_certificate p (pw p k) a N A T s t hp posq hd ha sizeA lead high cert)

/-- The embedding of `E = (ℤ/q)[w]/(f₀)` into the tower packet with a scalar unit, with
separability given by a Bézout certificate modulo `p`. -/
theorem tower_inclusion_certificate (p k F N A D E a S S0 T u v S₂ s t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (huv : Γ ⊢[PRAAx] rem (u * v) (pw p k) ≐ one)
    (cert : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (a + a)) ⟶
      rem (entry (Syn.shift (scalarPolyMul a a (derivativeSequence a A) s)) (var 0)) (Syn.shift p) ≐
        rem (entry (Syn.shift (scalarPolyMul (succ a) (pred a) A t)) (var 0) + eqb (var 0) zero)
          (Syn.shift p))) :
    let q := pw p k
    let U0 := coeffScale q F u (basis q F zero)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let u0 := packedEval q F R S (basis q F one) a s
    let W := newtonRoot q F R S (succ a) A (basis q F one) u0 (D * k)
    let R0 := generatorRelation q a (residueVector q a A)
    Γ ⊢[PRAAx] coeffHom packedEvalBody q a R0 S0 q F R S (packedEvalData q F R S W a) := by
  have posp := le_trans Common.one_le_two hp
  have hd : Γ ⊢[PRAAx] dvd p (pw p k) :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one (pw p k) := pw_one_le posp k
  have hFa : Γ ⊢[PRAAx] a + E * a ≐ F :=
    (by ipra_ring : Γ ⊢[PRAAx] a + E * a ≐ (one + E) * a).eqTrans ((congrMul hIE (.eqRefl a)).eqTrans hFD)
  have sizeA : Γ ⊢[PRAAx] lt (succ a) N :=
    lt_of_le_of_lt (le_congr (.eqRefl _)
      ((by ipra_ring : Γ ⊢[PRAAx] succ a + E * a ≐ succ (a + E * a)).eqTrans (congrSucc hFa))
      (le_add_right (succ a) (E * a))) size
  have hq : Γ ⊢[PRAAx] le two (pw p k) :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one :=
    (congrAp2 remF hA1 (.eqRefl (pw p k))).eqTrans
      (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  exact tower_inclusion_separable p k F N A D E a S S0 T u v S₂ s hp hk hF hFD size ha hIE haN hA1 high huv
    (separable_of_certificate p (pw p k) a N A T s t hp posq hd ha sizeA lead high cert)

#print axioms derivative_sequence_at
#print axioms packed_deriv_as_eval
#print axioms packed_eval_certificate
#print axioms separable_of_certificate
#print axioms tower_root_certificate
#print axioms tower_inclusion_certificate

end LeanProofs.IPRA.Algebra.FiniteSeries
