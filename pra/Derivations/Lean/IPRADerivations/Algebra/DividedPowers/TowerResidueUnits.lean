import IPRADerivations.Algebra.DividedPowers.TowerTableQuotient
import IPRADerivations.Algebra.DividedPowers.TowerJetQuotient
import IPRADerivations.Algebra.DividedPowers.TowerJetUnit
import IPRADerivations.Algebra.DividedPowers.TableUnitIff
import IPRADerivations.Algebra.FiniteSeries.TowerUnitLiftLevel
import IPRADerivations.Algebra.FiniteSeries.TowerResidueExact

/-! # The residue map of a ramified tower detects units

For the tower packet `𝒜′ = (ℤ/p^k)[Y]/(f₀(Y)^D − pU₀)` with `U₀` invertible and
its residue packet `𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)` at any level `1 ≤ I ≤ D`: at
positive length, a divided-power table or a truncated series over `𝒜′` is a
unit exactly when its residue over `𝒜̄` is
(`TableRing.tower_table_residue_isUnit_iff`,
`OrdinaryRing.tower_jet_residue_isUnit_iff`).

A unit of the ring over `𝒜̄` has an invertible constant term in `𝒜̄`
(`table_constant_inverse_of_unit`). An inverse there is the residue of an
element of `𝒜′`, by the section (`tower_residue_inverse_lift`), so
`tower_unit_lift_level` inverts the constant term in `𝒜′`, and a table or a
series with an invertible constant term is a unit. The exponents `k`, `D`,
`I` and the length are terms; no ideal is used. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis generatorRelation generator_relation_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
open LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing (two_le_prime_power)

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
/-- `p ∣ p^k` for `2 ≤ p` and `1 ≤ k`. -/
theorem prime_dvd_prime_power (p k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hk : Γ ⊢[PRAAx] le one k) : Γ ⊢[PRAAx] dvd p (pw p k) :=
  dvd_congr_left (pw_one p)
    (pw_dvd_pw (Common.pos_of_one_le (le_trans Common.one_le_two hp)) hk)

/-- An inverse in `𝒜̄` of the residue of `c` is the residue of an element of `𝒜′`. -/
theorem tower_residue_inverse_lift (p q F G N A D I E a S T U0 c β : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0))))
    (h :
      let r := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let x := pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)
      Γ ⊢[PRAAx] coeffMul p G r T β (inst2 (composeBody projectBody packedEvalBody) c x) ≐
        coeffUnit p G r T) :
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let r := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let x := pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)
    Γ ⊢[PRAAx] coeffMul p G r T (inst2 (composeBody projectBody packedEvalBody) c x)
        (inst2 (composeBody projectBody packedEvalBody)
          (packedEval q F R S (basis q F one) G β) x) ≐ coeffUnit p G r T := by
  intro R r x
  have posp := le_trans Common.one_le_two hp
  have hG1 := le_trans Common.one_le_two hG
  have sec := tower_residue_section p q F G N A D I E a S T U0 β
    hp hq hd hF hFD size hG hGI hIE haN lead high
  refine (mul_pair_congr p G r T (.eqRefl _) sec).eqTrans ?_
  refine (coeff_scalar_right p G r T one _ β posp hG1).eqTrans ?_
  refine (one_product p G r T _ β posp).eqTrans ?_
  exact (coeff_mul_comm p G r T _ β posp hG1).eqTrans h

/-- At positive length, a divided-power table over the tower packet is a unit exactly when its
residue is. -/
theorem tower_table_residue_isUnit_iff (p k F G N A D I E a S T U0 V S₂ L : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (hI : Γ ⊢[PRAAx] le one I)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (hn : Γ ⊢[PRAAx] le one L)
    (e : Carrier (towerTableContext p (pw p k) F N A D S U0 L (two_le_prime_power p k hp hk) hF)) :
    IsUnit (towerTableResidue p (pw p k) F G N A D I E a S T U0 L hp (two_le_prime_power p k hp hk) (prime_dvd_prime_power p k hp hk) hF hFD size hG hGI hIE haN lead high e) ↔ IsUnit e := by
  constructor
  · intro h
    induction e using table_ind (towerTableContext p (pw p k) F N A D S U0 L (two_le_prime_power p k hp hk) hF) with
    | _ Z =>
      have hq := two_le_prime_power p k hp hk
      obtain ⟨β, hβ⟩ := table_constant_inverse_of_unit (towerResidueTableContext p G N A I T L hp hG)
        (jetMap (composeBody projectBody packedEvalBody) L
          (pairT (pairT p F) (packedEvalData p G (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) Z) hn h
      have e0 := jet_map_at (Γ := Γ) (composeBody projectBody packedEvalBody) L
        (pairT (pairT p F) (packedEvalData p G (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) Z zero hn
      have resid := tower_residue_inverse_lift p (pw p k) F G N A D I E a S T U0 (entry Z zero) β
        hp hq (prime_dvd_prime_power p k hp hk) hF hFD size hG hGI hIE haN lead high
        ((mul_pair_congr p G _ T (.eqRefl β) e0.eqSymm).eqTrans hβ)
      have lift := tower_unit_lift_level p k F G N A D I E a S T U0 V S₂ (entry Z zero) _
        hp hk hF hFD size hG hGI hIE hI haN lead high inv resid
      exact table_unit_of_constant_inverse _ Z _
        ((coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq)
          (le_trans Common.one_le_two hF)).eqTrans lift)
  · exact fun h => h.map _

#print axioms prime_dvd_prime_power
#print axioms tower_residue_inverse_lift
#print axioms tower_table_residue_isUnit_iff

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis generatorRelation generator_relation_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing (towerTableContext towerResidueTableContext
  prime_dvd_prime_power tower_residue_inverse_lift)

/-- At positive length, a truncated series over the tower packet is a unit exactly when its
residue is. -/
theorem tower_jet_residue_isUnit_iff (p k F G N A D I E a S T U0 V S₂ L : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (hI : Γ ⊢[PRAAx] le one I)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (hn : Γ ⊢[PRAAx] le one L)
    (e : Jet (towerTableContext p (pw p k) F N A D S U0 L (two_le_prime_power p k hp hk) hF)) :
    IsUnit (towerJetResidue p (pw p k) F G N A D I E a S T U0 L hp (two_le_prime_power p k hp hk) (prime_dvd_prime_power p k hp hk) hF hFD size hG hGI hIE haN lead high e) ↔ IsUnit e := by
  constructor
  · intro h
    induction e using jet_ind (towerTableContext p (pw p k) F N A D S U0 L (two_le_prime_power p k hp hk) hF) with
    | _ Z =>
      have hq := two_le_prime_power p k hp hk
      obtain ⟨β, hβ⟩ := jet_constant_inverse_of_unit (towerResidueTableContext p G N A I T L hp hG)
        (jetMap (composeBody projectBody packedEvalBody) L
          (pairT (pairT p F) (packedEvalData p G (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) Z) hn h
      have e0 := jet_map_at (Γ := Γ) (composeBody projectBody packedEvalBody) L
        (pairT (pairT p F) (packedEvalData p G (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) Z zero hn
      have resid := tower_residue_inverse_lift p (pw p k) F G N A D I E a S T U0 (entry Z zero) β
        hp hq (prime_dvd_prime_power p k hp hk) hF hFD size hG hGI hIE haN lead high
        ((mul_pair_congr p G _ T (.eqRefl β) e0.eqSymm).eqTrans hβ)
      have lift := tower_unit_lift_level p k F G N A D I E a S T U0 V S₂ (entry Z zero) _
        hp hk hF hFD size hG hGI hIE hI haN lead high inv resid
      exact jet_unit_of_constant_inverse _ Z _ hn
        ((coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq)
          (le_trans Common.one_le_two hF)).eqTrans lift)
  · exact fun h => h.map _

#print axioms tower_jet_residue_isUnit_iff

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
