import IPRADerivations.Algebra.FiniteSeries.SubstitutionHom
import IPRADerivations.Algebra.FiniteSeries.CoordinateEvaluation

/-! # Truncation of the tower packet

Let `f₀` be monic of degree `a` with scalar coefficients `A`. For `I ≤ D`
(`I + E = D`) the packets

  `𝔓_D = (ℤ/q)[Y]/(f₀(Y)^D)`  (degree `F = D·a`)   and   `𝔓_I = (ℤ/q)[Y]/(f₀(Y)^I)`  (degree `G = I·a`)

are substitution packets with `Z = 0`. In `𝔓_I` the generator satisfies
`f₀(Y)^D = f₀(Y)^I·f₀(Y)^E = 0`, so by the universal property evaluation at
the generator is a coefficient homomorphism `𝔓_D → 𝔓_I`
(`tower_truncation_hom`). With `q = p` this is the map
`k[X]/(X^D) → k[X]/(X^I)` for `k = 𝔽_p[w]/(f₀)`, the second half of the
residue map of the tower packet `(ℤ/p^k)[Y]/(f₀(Y)^D − pU)`. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation generator_relation_lt)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- In `(ℤ/q)[Y]/(f₀(Y)^I)` the generator satisfies the relation of `(ℤ/q)[Y]/(f₀(Y)^D)`, `I ≤ D`. -/
theorem tower_truncation_root (q F G N A D I E a S T : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (hA : Γ ⊢[PRAAx] jetVanishAbove q G N (scalarImage q G N A) a)
    (top : Γ ⊢[PRAAx] entry (scalarImage q G N A) a ≐ basis q G zero) :
    let R := generatorRelation q F (substitutionVector q F N A D (coeffZero q F))
    let r := generatorRelation q G (substitutionVector q G N A I (coeffZero q G))
    Γ ⊢[PRAAx] packedEval q G r T (basis q G one) F (coeffPower q F R S (basis q F one) F) ≐
      coeffPower q G r T (basis q G one) F := by
  intro R r
  have pos := le_trans Common.one_le_two hq
  have hG1 := le_trans Common.one_le_two hG
  have hr : Γ ⊢[PRAAx] lt r (pw q G) := generator_relation_lt q G _ pos
  have hGF : Γ ⊢[PRAAx] le G F :=
    le_congr hGI
      ((by ipra_ring : Γ ⊢[PRAAx] I * a + E * a ≐ (I + E) * a).eqTrans
        ((congrMul hIE (.eqRefl a)).eqTrans hFD))
      (le_add_right (I * a) (E * a))
  have sizeG : Γ ⊢[PRAAx] lt (succ G) N := lt_of_le_of_lt (Common.succ_le_succ hGF) size
  have subI := monic_substitution q G N A I a T (coeffZero q G) hq hG hGI sizeG hA top
    (Coefficients.scalar_zero_vec q G one)
  have powD : Γ ⊢[PRAAx]
      coeffPower q G r T (towerEval q G r T (basis q G one) N (scalarImage q G N A)) D ≐ coeffZero q G :=
    (coeff_power_congr q G r T (.eqRefl _) hIE.eqSymm).eqTrans
      ((coeff_power_add q G r T _ I E hq hG1 hr).eqTrans
        ((mul_pair_congr _ _ _ _ subI (.eqRefl _)).eqTrans (Coefficients.empty_left_product q G r T _)))
  have evZ : Γ ⊢[PRAAx] packedEval q G r T (basis q G one) F (coeffZero q F) ≐ coeffZero q G :=
    (monic_eval_at _ _ _ _ _ _ _).eqSymm.eqTrans (monic_eval_additive q G r T (basis q G one) F pos).andE₁
  exact substitution_root q F N A D a S (coeffZero q F) G r T (basis q G one) hq hF hFD size hG1 hr hA top
    (powD.eqTrans evZ.eqSymm)

/-- Evaluation at the generator maps `(ℤ/q)[Y]/(f₀(Y)^D)` to `(ℤ/q)[Y]/(f₀(Y)^I)` for `I ≤ D`. -/
theorem tower_truncation_hom (q F G N A D I E a S T : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (hA : Γ ⊢[PRAAx] jetVanishAbove q G N (scalarImage q G N A) a)
    (top : Γ ⊢[PRAAx] entry (scalarImage q G N A) a ≐ basis q G zero) :
    let R := generatorRelation q F (substitutionVector q F N A D (coeffZero q F))
    let r := generatorRelation q G (substitutionVector q G N A I (coeffZero q G))
    Γ ⊢[PRAAx] coeffHom packedEvalBody q F R S q G r T (packedEvalData q G r T (basis q G one) F) := by
  intro R r
  have pos := le_trans Common.one_le_two hq
  exact MonicCoefficients.monic_eval_hom q F R S G r T (basis q G one) hq hF (generator_relation_lt q F _ pos)
    (le_trans Common.one_le_two hG) (generator_relation_lt q G _ pos)
    (tower_truncation_root q F G N A D I E a S T hq hF hFD size hG hGI hIE hA top)

#print axioms tower_truncation_root
#print axioms tower_truncation_hom

end LeanProofs.IPRA.Algebra.FiniteSeries
