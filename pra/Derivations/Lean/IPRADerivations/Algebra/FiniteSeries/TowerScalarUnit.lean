import IPRADerivations.Algebra.FiniteSeries.TowerWordResidual
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # The tower packet with a scalar unit

For the tower packet `(ℤ/q)[Y]/(f₀(Y)^D − p·u)` with a scalar unit `u`,
`uv ≡ 1` modulo `q`, the two remaining hypotheses of the kernel lift are
facts about numbers:

* `pred_rem_of_dvd`: `q − 1 ≡ p − 1` modulo `p` whenever `p ∣ q`;
* `monic_scalar_unit_inverse`: the scalars `u·1` and `v·1` are inverse in every
  monic packet of modulus `q`.

`tower_kernel_lift_scalar` and `tower_word_residual_scalar` are the kernel
lift and the word residual in that case. Their hypotheses on the packet are
`p ∣ q`, the degrees `F = D·a`, `G = I·a`, `I + E = D`, the truncation order
`N`, the monic coefficient sequence of `f₀` modulo `q`, and `uv ≡ 1`. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem succ_mul_succ_expand (a b : PTm n) :
    Γ ⊢[PRAAx] succ a * succ b ≐ succ (a + succ a * b) := by
  apply deriveNat; ipra_simps; ring

/-- `q − 1 ≡ p − 1` modulo `p` for every positive multiple `q` of `p`. -/
theorem pred_rem_of_dvd (p q : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] dvd p q) : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p := by
  have hM := Common.pos_of_one_le hp
  have factor := eq_of_dvd' hM hd
  ipra_cases (zero_or_succ (quo q p)) as [z,s] with [hp,hq,hM,factor]
  · exact lt_zero_absurd _ (le_congr (.eqRefl one)
      (factor.eqTrans ((congrMul (.eqRefl p) z).eqTrans (mul_zero p))) hq)
  · exact (congrAp2 remF
      ((congrPred factor).eqTrans ((congrPred ((congrMul hM s).eqTrans
        (succ_mul_succ_expand (pred p) (pred (quo q p))))).eqTrans
          ((pred_succ _).eqTrans (congrAdd (.eqRefl _) (congrMul hM.eqSymm (.eqRefl _))))))
      (.eqRefl _)).eqTrans
      ((Division.div_mod_add_mul (x := pred p) (k := pred (quo q p)) hM).andE₂.eqTrans
        (Division.div_mod_of_lt hM (Common.pred_lt hM)).andE₂)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients]

/-- Scalars that are inverse modulo `q` are inverse in every monic packet of modulus `q`. -/
theorem monic_scalar_unit_inverse (q F R S u v : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (huv : Γ ⊢[PRAAx] rem (u * v) q ≐ one) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F u (basis q F zero)) (coeffScale q F v (basis q F zero)) ≐
      coeffUnit q F R S := by
  have pos := le_trans Common.one_le_two hq
  refine (mul_scaled_basis q F R S u v hq hF hR).eqTrans ?_
  refine (coeff_scale_rem q F (u * v) (basis q F zero) pos).eqTrans ?_
  exact (scale_scalar_congr q F (basis q F zero) huv).eqTrans
    ((scale_one_basis q F R S hq hF hR).eqTrans (MonicCoefficients.unit_basis q F R S hq hF hR).eqSymm)

variable [CoordinateCoefficients] [PackedMonicCoefficients]

/-- The kernel lift for the tower packet `(ℤ/q)[Y]/(f₀(Y)^D − p·u)` with a scalar unit `u`. -/
theorem tower_kernel_lift_scalar (p q F G N A D I E a S T u v S₂ c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0))))
    (huv : Γ ⊢[PRAAx] rem (u * v) q ≐ one)
    (hz : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) c
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) ≐
          coeffZero p G) :
    Γ ⊢[PRAAx] coeffScale q F one c ≐
      coeffMul q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero))))) S
        (coeffPower q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero))))) S
          (packedEval q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero))))) S (basis q F one) (succ a) A) I)
        (towerCofactor p q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero))))) S S₂ N A a I E G (coeffScale q F v (basis q F zero)) c) := by
  have posq := le_trans Common.one_le_two hq
  have posp := le_trans Common.one_le_two hp
  have hF1 := le_trans Common.one_le_two hF
  have hR := generator_relation_lt (Γ := Γ) q F
    (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero)))) posq
  exact tower_kernel_lift_monic p q F G N A D I E a S T (coeffScale q F u (basis q F zero)) (coeffScale q F v (basis q F zero)) S₂ c
    hp hq hd (pred_rem_of_dvd p q posp posq hd) hF hFD size hG hGI hIE haN lead high
    (monic_scalar_unit_inverse q F _ S u v hq hF1 hR huv) hz

/-- The word residual for the tower packet `(ℤ/q)[Y]/(f₀(Y)^D − p·u)` with a scalar unit `u`. -/
theorem tower_word_residual_scalar (p q F G N A D I E a S T u v S₂ d L P B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0))))
    (huv : Γ ⊢[PRAAx] rem (u * v) q ≐ one)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) P)
    (low : Γ ⊢[PRAAx] jetVanish q F (wordLength d L) P (wordBlock d L * two))
    (norm : Γ ⊢[PRAAx] jetAdd q F (wordLength d L) (jetZero q F (wordLength d L)) P ≐ P)
    (other : Γ ⊢[PRAAx] wordLow d L q F B two)
    (same : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L)
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) P ≐
        jetMap (composeBody projectBody packedEvalBody) (wordLength d L)
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) (wordTable d L q F B)) :
    Γ ⊢[PRAAx]
      wordLow d L q F
        (towerWordResidual p q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero))))) S S₂ N A a I E G (coeffScale q F v (basis q F zero)) d L P (wordTable d L q F B)) two ⋏
      (P ≐ jetAdd q F (wordLength d L) (wordTable d L q F B)
        (jetAct q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero))))) S (wordLength d L)
          (coeffPower q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero))))) S
          (packedEval q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero))))) S (basis q F one) (succ a) A) I)
          (wordTable d L q F
            (towerWordResidual p q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero))))) S S₂ N A a I E G (coeffScale q F v (basis q F zero)) d L P (wordTable d L q F B))))) := by
  have posq := le_trans Common.one_le_two hq
  have posp := le_trans Common.one_le_two hp
  have hF1 := le_trans Common.one_le_two hF
  have hR := generator_relation_lt (Γ := Γ) q F
    (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero)))) posq
  exact tower_word_residual p q F G N A D I E a S T (coeffScale q F u (basis q F zero)) (coeffScale q F v (basis q F zero)) S₂ d L P B
    hp hq hd (pred_rem_of_dvd p q posp posq hd) hF hFD size hG hGI hIE haN lead high
    (monic_scalar_unit_inverse q F _ S u v hq hF1 hR huv) supp low norm other same

#print axioms pred_rem_of_dvd
#print axioms monic_scalar_unit_inverse
#print axioms tower_kernel_lift_scalar
#print axioms tower_word_residual_scalar

end LeanProofs.IPRA.Algebra.FiniteSeries
