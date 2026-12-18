import IPRADerivations.Algebra.FiniteSeries.TowerResidueHom
import IPRADerivations.Algebra.FiniteSeries.TowerScalarUnit
import IPRADerivations.Algebra.FiniteSeries.MonicSequence

/-! # The residue map of a ramified tower from the shape of the defining polynomial

`tower_residue_hom` takes two statements about the image of the defining
polynomial `f₀` in the residue packet: its entries above the degree vanish,
and its leading entry is one. The statements about the tower packet take
instead the two conditions on the coefficients of `f₀` as numbers: the
leading coefficient is one modulo `q`, and the coefficients above the degree
are divisible by `q`.

* `tower_residue_hom_of_lead`: under those two conditions, the residue map
  `(ℤ/q)[Y]/(f₀(Y)^D − pU₀) → (ℤ/p)[y]/(f₀(y)^I)` is a coefficient
  homomorphism, and the two relation codes are below their packet sizes.
* `tower_residue_hom_prime_power`: the same at precision `q = p^k`, `k ≥ 1`,
  where `p ∣ q` and `2 ≤ q` need no hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation
  subst_generatorRelation generator_relation_lt)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
variable [PackedMonicCoefficients]
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The residue map of the tower packet is a coefficient homomorphism when the defining
polynomial has leading coefficient one modulo `q` and coefficients divisible by `q` above its
degree. -/
theorem tower_residue_hom_of_lead (p q F G N A D I E a S T U0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))) :
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let r := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    Γ ⊢[PRAAx] lt R (pw q F) ⋏ lt r (pw p G) ⋏
      coeffHom (composeBody projectBody packedEvalBody) q F R S p G r T
        (pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)) := by
  intro R r
  have posp := le_trans Common.one_le_two hp
  have posq := le_trans Common.one_le_two hq
  have hG1 := le_trans Common.one_le_two hG
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have hr : Γ ⊢[PRAAx] lt r (pw p G) := generator_relation_lt p G _ posp
  have hpred := pred_rem_of_dvd p q posp posq hd
  have hAp := scalar_image_vanish p q G N A a posp posq hd high
  have topp := scalar_image_top p q G r T N A a hp posq hd hG1 hr haN lead
  exact .andI hR (.andI hr (tower_residue_hom p q F G N A D I E a S zero T U0 hp hq hd hpred
    hF hFD size hG hGI hIE hAp topp))

/-- The residue map of the tower packet at precision `p^k`. -/
theorem tower_residue_hom_prime_power (p k F G N A D I E a S T U0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0)))) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let r := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    Γ ⊢[PRAAx] le two q ⋏ lt R (pw q F) ⋏ lt r (pw p G) ⋏
      coeffHom (composeBody projectBody packedEvalBody) q F R S p G r T
        (pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)) := by
  intro q R r
  have pos := le_trans Common.one_le_two hp
  have hq : Γ ⊢[PRAAx] le two (pw p k) := le_trans hp (le_base_pw hk)
  have hd : Γ ⊢[PRAAx] dvd p (pw p k) :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le pos) hk)
  exact .andI hq (tower_residue_hom_of_lead p (pw p k) F G N A D I E a S T U0 hp hq hd
    hF hFD size hG hGI hIE haN lead high)

#print axioms tower_residue_hom_of_lead
#print axioms tower_residue_hom_prime_power

end LeanProofs.IPRA.Algebra.FiniteSeries
