import IPRADerivations.Algebra.DividedPowers.ProjectedPrimeSquare

/-! # Multiplication by an inert prime vanishes below `p²`, from one complex multiplication

Let `p` be an odd prime and `δ` a number with `x² + δ` rootless modulo `p`.
In a coefficient algebra at precision `p^k`, `k > d`, let `α` be fixed by the
unit with `α² = −δ`, and let a series `g` realize the speed `α` on the
translated coordinate of the curve with parameter `a`: `Y(αz) = g(Y)`. Then
the multiplication series of `p`, reduced modulo `p`, vanishes below `p²`
when `p² ≤ d + 1` (`projected_prime_square_of_speed`).

The argument is the one of `projected_prime_square`, which treats the fourth
root of `63` and `δ = 7`: the reduced series of `p` has no rows prime to `p`,
commutes with the reduced multiplication by a primitive residue and with the
reduction of `g`, whose linear row `ᾱ` satisfies `ᾱ^p = −ᾱ`
(`frobenius_opposite_root`); `prime_square_vanish` concludes. Here the speed
and its realization are hypotheses, so the statement holds for every
discriminant: an action of `√−δ` forces height two at every prime where
`−δ` is not a square. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt subst_residueRelation)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_log_negative)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (base_divides_power primitiveSeed primitive_seed_unit)
open Primes (prime)
open Coefficients CoordinateCoefficients PackedMonicCoefficients MonicCoefficients
open TableRing
open OrdinaryRing
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.PTm (num)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
/-- `2(q−1)` is not divisible by `q > 2`. -/
theorem two_opposite_odd (q : PTm n) (h2 : Γ ⊢[PRAAx] le two q) (big : Γ ⊢[PRAAx] lt two q) :
    Γ ⊢[PRAAx] neg (dvd q (pred q + pred q * one)) := by
  have pos : Γ ⊢[PRAAx] le one q := le_trans Common.one_le_two h2
  have hM := Common.pos_of_one_le pos
  refine .impI ?_
  have same := ModularArithmetic.rem_eq_of_dvd_opposite q (pred q) one pos.wk Prf.hyp0
  have e : ((dvd q (pred q + pred q * one)) :: Γ) ⊢[PRAAx] pred q ≐ one :=
    (Euler.rem_small h2.wk (Common.pred_lt hM.wk)).eqSymm.eqTrans (same.eqTrans (Euler.rem_small h2.wk h2.wk))
  have q2 : ((dvd q (pred q + pred q * one)) :: Γ) ⊢[PRAAx] q ≐ two := hM.wk.eqTrans (congrSucc e)
  exact le_lt_absurd _ (le_refl two) (lt_congr (.eqRefl _) q2 big.wk)

/-- Multiplication by `p` vanishes below `p²` in the reduction modulo `p` of an algebra at
precision `p^k` in which a square root of `−δ` acts on the translated coordinate. -/
theorem projected_prime_square_of_speed (p k D R S d a δ α g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one) (big : Γ ⊢[PRAAx] lt two p)
    (miss : Γ ⊢[PRAAx] noRoot p δ)
    (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] le one d) (hdk : Γ ⊢[PRAAx] lt d k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (αfixk : Γ ⊢[PRAAx] coeffMul (pw p k) D R S (coeffUnit (pw p k) D R S) α ≐ α)
    (sq : Γ ⊢[PRAAx] coeffMul (pw p k) D R S α α ≐
      coeffScale (pw p k) D (pred (pw p k)) (coeffScalar (pw p k) D R S δ))
    (real : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) α (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) g)
    (size : Γ ⊢[PRAAx] le (p * p) (succ d)) :
    let U := residueRelation (pw p k) p D R
    let A := inst2 projectBody a (pairT p D)
    Γ ⊢[PRAAx] jetVanish p D (succ d) (scalarAction p D U zero d A p) (p * p) := by
  intro U A
  let q := pw p k
  let x := pairT p D
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp.andE₁ (le_base_pw hk)
  have pos := le_trans Common.one_le_two hp.andE₁
  have qpos := le_trans Common.one_le_two hq
  have hu := residue_relation_lt q p D R pos
  have hom := full_hom q p D R S zero hq hp.andE₁ (base_divides_power p k hp.andE₁ hk) hD hR
  let c : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
  let t : TableContext Γ := ⟨p,D,U,zero,d,hp.andE₁,hD,hu⟩
  let f := scalarAction p D U zero d A p
  have sfix : ∀ m : PTm n, Γ ⊢[PRAAx] coeffMul q D R S (coeffUnit q D R S) (coeffScalar q D R S m) ≐
      coeffScalar q D R S m := fun m => scalar_unit_fixed q D R S m hq hD hR
  -- the reduced multiplication by `p`
  have fix : Γ ⊢[PRAAx] jetAct p D U zero (succ d) (coeffUnit p D U zero) f ≐ f := scalar_action_fixed t A p
  have realp := translated_scalar_action p k D R S d a p hp hq hD hR hd pos
  have Pf := projected_realization p k D R S d a _ _ hp hd hdk hD hR (sfix p) realp
  have mp := scalar_action_map c t projectBody x a p hom
  dsimp only [c,t] at mp
  have f0 : Γ ⊢[PRAAx] jetVanish p D (succ d) f one := by
    have h := Pf.1
    ipra_rw [mp] at h using [subst_jetVanish]
    exact h
  have away := rows_away_prime p D U zero d A hp hD hu
  -- the reduced multiplication by the primitive residue
  have unit := primitive_seed_unit p hp
  have hl : Γ ⊢[PRAAx] le one (primitiveSeed p) := by
    refine .orE (zero_or_succ (primitiveSeed p)) ?_ (Common.one_le_of_pos Prf.hyp0)
    exact .botE _ (unit.andE₂.wk.impE ((congrAp2 remF (.eqRefl _) (.eqRefl _)).eqTrans
      ((congrAp2 remF Prf.hyp0 (.eqRefl _)).eqTrans (rem_zero _))))
  have realg := translated_scalar_action p k D R S d a (primitiveSeed p) hp hq hD hR hd hl
  have Pg := projected_realization p k D R S d a _ _ hp hd hdk hD hR (sfix _) realg
  have G1 := Pg.2.1.eqTrans (map_scalar_value projectBody q D R S p D U zero x (primitiveSeed p)
    qpos pos hom)
  -- the reduced speed
  have Pα := projected_realization p k D R S d a α g hp hd hdk hD hR αfixk real
  let ᾱ := inst2 projectBody α x
  have αfix := project_fixed q p D R α hp.andE₁ hD
  have scal := hom_nat_scale_at projectBody q D p D x (pred q)
    (hom_nat_scale_of_coeff_hom projectBody q D R S p D U zero x qpos pos hom)
  have αsq : Γ ⊢[PRAAx] coeffMul p D U zero ᾱ ᾱ ≐ coeffScale p D (pred p) (coeffScalar p D U zero δ) :=
    (coeff_map_mul projectBody _ _ _ _ _ _ _ _ x _ _ hom).eqSymm.eqTrans
      ((congrInst2 projectBody sq (.eqRefl _)).eqTrans
        ((coeff_map_scale projectBody _ _ _ _ _ _ _ _ scal).eqTrans
          ((scalar_right_congr _ _ _ (map_scalar_value projectBody _ _ _ _ _ _ _ _ x _ qpos pos hom)).eqTrans
            ((coeff_scale_rem _ _ _ _ pos).eqTrans
              (scalar_left_congr p D _ (pred_power_rem p k hp.andE₁ hk))))))
  have αfrob := frobenius_opposite_root p D U zero δ ᾱ hp hodd hD hu miss αfix αsq
  -- the inverse of `ᾱ`
  let x7 := pred p * δ
  have nd7 : Γ ⊢[PRAAx] neg (dvd p x7) := by
    have h := (noRoot_log_negative p one δ hp (le_refl _) miss).andE₁
    refine .impI (h.wk.impE ?_)
    exact dvd_congr (congrMul (congrPred (pw_one p).eqSymm) (.eqRefl _)) Prf.hyp0
  let e := pw x7 (monus p two)
  have predp : Γ ⊢[PRAAx] pred p ≐ succ (monus p two) :=
    (congrPred (prime_eq_succ_succ hp)).eqTrans (pred_succ _)
  have inv : Γ ⊢[PRAAx] rem (x7 * e) p ≐ one :=
    (congrAp2 remF ((mul_comm _ _).eqTrans ((pw_succ x7 (monus p two)).eqSymm.eqTrans
      (congrAp2 powF predp.eqSymm (.eqRefl x7)))) (.eqRefl _)).eqTrans
      ((RSA.fermat_unit_at hp nd7).eqTrans (Euler.rem_small hp.andE₁ hp.andE₁))
  let ū := coeffUnit p D U zero
  let w := coeffMul p D U zero ᾱ (coeffScale p D e ū)
  have αinv : Γ ⊢[PRAAx] coeffMul p D U zero ᾱ w ≐ ū :=
    (coeff_mul_assoc _ _ _ _ _ _ _ hp.andE₁ hD hu).eqSymm.eqTrans
      ((mul_pair_congr _ _ _ _ (αsq.eqTrans (scale_mul _ _ _ _ _ pos)) (.eqRefl _)).eqTrans
        (scalar_unit_inverse p D U zero x7 e hp.andE₁ hD hu inv))
  exact prime_square_vanish p D U zero d f _ _ ᾱ w hp hD hu hd fix f0 away Pg.1 G1 Pg.2.2
    Pα.1 Pα.2.1 αfix αinv αfrob (two_opposite_odd p hp.andE₁ big) Pα.2.2 size

#print axioms two_opposite_odd
#print axioms projected_prime_square_of_speed

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
