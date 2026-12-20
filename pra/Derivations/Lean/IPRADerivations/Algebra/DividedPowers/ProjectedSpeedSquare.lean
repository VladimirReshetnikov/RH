import IPRADerivations.Algebra.DividedPowers.ProjectedSeptic
import IPRADerivations.Algebra.DividedPowers.ScalarActionLeading
import IPRADerivations.Algebra.DividedPowers.OrdinaryPrimeVelocity
import IPRADerivations.Algebra.FiniteSeries.SepticFrobenius
import IPRADerivations.Algebra.FiniteSeries.ScalarUnits
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.FrameNormalization
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue

/-! # Multiplication by an inert prime vanishes below `p²`, from one complex multiplication

Let `p` be an odd prime and `δ` a number with `x² + δ` rootless modulo `p`.
In a coefficient algebra at precision `p^k`, `k > d`, let `α` be fixed by the
unit with `α² = −δ`, and let a series `g` realize the speed `α` on the
translated coordinate of the curve with parameter `a`: `Y(αz) = g(Y)`. Then
the multiplication series of `p`, reduced modulo `p`, vanishes below `p²`
when `p² ≤ d + 1` (`projected_prime_square_of_speed`).

The reduced multiplication series has no rows prime to `p`. It commutes
with multiplication by a primitive residue and with the reduction of `g`,
whose linear row `ᾱ` satisfies `ᾱ^p = −ᾱ` (`frobenius_opposite_root`).
These are the two tests for `prime_square_vanish`. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_not_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (base_divides_power primitiveSeed maximal_unit_spec not_dvd_of_lt frameInverse frame_inverse)
open Primes (prime)
open Coefficients CoordinateCoefficients PackedMonicCoefficients MonicCoefficients
open TableRing
open OrdinaryRing
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
/-- The multiplication series of a prime vanishes at every index coprime to it. -/
theorem rows_away_prime (q F R S N a : PTm n) (hp : Γ ⊢[PRAAx] prime q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] rowsAway q F (succ N) (scalarAction q F R S N a q) := by
  have hq := hp.andE₁
  have fix : Γ ⊢[PRAAx] jetAct q F R S (succ N) (coeffUnit q F R S) (scalarAction q F R S N a q) ≐
      scalarAction q F R S N a q :=
    scalar_action_fixed (⟨q,F,R,S,N,hq,hF,hR⟩ : TableContext Γ) a q
  unfold rowsAway
  ipra_enter [hi,hnd] with [hp,fix,hq,hF,hR] using [subst_scalarAction,subst_coeffZero,
    LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry,subst_jetAct,subst_coeffUnit,
    Fermat.subst_prime,pw,dvd]
  ipra_scope i sh Δ shifting [q,F,R,S,N,a]
  have row := prime_rows (⟨q',F',R',S',N',hq,hF,hR⟩ : TableContext Δ) a' i hp hi hnd
  exact ((jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm.eqTrans (entry_congr fix (.eqRefl i))).eqSymm.eqTrans row

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
/-- `2(q−1)` is not divisible by `q > 2`. -/
theorem two_opposite_odd (q : PTm n) (h2 : Γ ⊢[PRAAx] le two q) (big : Γ ⊢[PRAAx] lt two q) :
    Γ ⊢[PRAAx] neg (dvd q (pred q + pred q * one)) := by
  unfold neg
  ipra_enter [h] with [h2,big]
  have hM := Common.pos_of_two_le h2
  have same := ModularArithmetic.rem_eq_of_dvd_opposite q (pred q) one (Common.one_le_of_pos hM) h
  have e := (Euler.rem_small h2 (Common.pred_lt hM)).eqSymm.eqTrans (same.eqTrans (Euler.rem_small h2 h2))
  exact le_lt_absurd _ (le_refl two) (lt_congr (.eqRefl _) (hM.eqTrans (congrSucc e)) big)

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
  have hl : Γ ⊢[PRAAx] le one (primitiveSeed p) :=
    Common.one_le_of_pos (Euler.pos_of_cop hp.andE₁ (maximal_unit_spec p hp.andE₁).andE₂)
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
  -- Since ᾱ² = −δ, multiply ᾱ by the inverse of (p−1)δ.
  have hp' := prime_eq_succ_pred hp
  have hpred : Γ ⊢[PRAAx] le one (pred p) :=
    Common.le_of_lt_succ (lt_congr (.eqRefl one) hp' hp.andE₁)
  let e := frameInverse p (pred p) δ
  have inv := frame_inverse p (pred p) δ hp
    (not_dvd_of_lt hpred (Common.pred_lt hp')) (noRoot_not_dvd pos miss)
  let ū := coeffUnit p D U zero
  let w := coeffMul p D U zero ᾱ (coeffScale p D e ū)
  have αinv : Γ ⊢[PRAAx] coeffMul p D U zero ᾱ w ≐ ū :=
    (coeff_mul_assoc _ _ _ _ _ _ _ hp.andE₁ hD hu).eqSymm.eqTrans
      ((mul_pair_congr _ _ _ _ (αsq.eqTrans (scale_mul _ _ _ _ _ pos)) (.eqRefl _)).eqTrans
        (scalar_unit_inverse p D U zero (pred p * δ) e hp.andE₁ hD hu inv))
  exact prime_square_vanish p D U zero d f _ _ ᾱ w hp hD hu hd fix f0 away Pg.1 G1 Pg.2.2
    Pα.1 Pα.2.1 αfix αinv αfrob (two_opposite_odd p hp.andE₁ big) Pα.2.2 size

#print axioms rows_away_prime
#print axioms two_opposite_odd
#print axioms projected_prime_square_of_speed

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
