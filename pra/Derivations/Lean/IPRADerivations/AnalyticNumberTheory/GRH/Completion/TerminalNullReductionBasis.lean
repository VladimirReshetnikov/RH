import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionInteger

/-! The nonnegative weights and their signed originals agree modulo the working prime power. Reducing a natural sum gives the same agreement. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalIntegerNormalization (normalize normalize_preserves_value normalize_integer integerCode)
open RationalGaussianEmbedding (embed subst_embed)
open SpreadCodedPAdicIntegrality (sDivisible_of_represents sDivisible_normalize sDivisible_zero_exp)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem basis_difference (q z : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let a : ZT n := ⟨fstT z,sndT z⟩
    Γ ⊢[PRAAx] dvd q (zabs (ZT.ofNat (basisWeight q z) - a)) := by
  intro a
  have eq : ZT.toZ Γ (ZT.ofNat (basisWeight q z) - a) =
      ZT.toZ Γ (ZT.ofNat q * ZT.ofNat (sndT z)) := by
    have r := natEq (eq_add_of_le hq)
    simp only [ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat]
    simp only [a,ZT.toZ,basisWeight,Q.mk_mul,Q.mk_add,Q.mk_one,map_mul,map_add,map_one] at r ⊢
    linear_combination -Groth.ι (Q.mk Γ (sndT z))*r
  exact dvd_of_eq' (Common.pos_of_one_le hq) ((zabs_congr eq).eqTrans (zabs_scale _ _))

theorem basis_agreement (p k z : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] agreesAt p k (natCode (basisWeight (pw p k) z))
      (integerCode (⟨fstT z,sndT z⟩ : ZT n)) :=
  agree_congr (.eqRefl _) (normalized_integer _) (agree_integers p k _ _ hp
    (basis_difference _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) _)))

theorem agree_remainder (p k t : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] agreesAt p k (natCode (rem t (pw p k))) (natCode t) := by
  let q := pw p k
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have div := natEq (div_mod_at (x := t) (Common.pos_of_one_le hq)).andE₁
  have e : ZT.toZ Γ (ZT.ofNat (rem t q) - ZT.ofNat t) =
      ZT.toZ Γ (ZT.ofNat q * -(ZT.ofNat (quo t q))) := by
    simp only [ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_ofNat]
    simp only [q,Q.mk_add,Q.mk_mul,map_add,map_mul] at div ⊢
    linear_combination -div
  exact agree_integers p k _ _ hp (dvd_of_eq' (Common.pos_of_one_le hq)
    ((zabs_congr e).eqTrans (zabs_scale _ _)))

#print axioms basis_difference
#print axioms basis_agreement
#print axioms agree_remainder

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
