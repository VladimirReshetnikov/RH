import IPRADerivations.Algebra.DividedPowers.RamifiedLeading
import IPRADerivations.Algebra.FiniteSeries.MonicParameter
import IPRADerivations.Algebra.FiniteSeries.MonicRelations
import IPRADerivations.Algebra.DividedPowers.InertThetaScalars

/-! # The ramified multiplier `−b·X^I` of a weighted packet

Let `q ≥ 2` be a modulus divisible by `p ≥ 2`, `I ≥ 2`, `D = I + I`, and let
`j·b ≡ 1` modulo `q`. In the weighted packet `X^D = p·u` with `u = −j²`, put
`P = (−b)·X^I`. Then (`ramified_multiplier`):

* `P` is fixed by the unit;
* `P·P = −p·1`: `X^I·X^I = X^D = p·u·1` and `b²·u ≡ −1`;
* the coordinate projection to the packet `(p, I, 0, 0)` is a coefficient
  homomorphism, and the projection of `P` is zero: `X^I` is the basis vector
  of index `I`, which has no coordinate below `I` (`project_basis_width`);
* the generator of `(p, I, 0, 0)` is nilpotent.

These are the hypotheses on the multiplier in `ramified_leading_product` and
`projected_null_speed_vanish`. The element `P` is the endomorphism of the
ramified criterion written as a scalar multiple of `X^I`
(`ramified_product_form` compares it with the product form). -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.FiniteAlgebra (basis_at)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt weighted_root_low)
open Coefficients CoordinateCoefficients PackedMonicCoefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] [MonicCoefficients] [PackedMonicCoefficients] in
/-- The basis vector of index `I` has zero projection at the width `I`. -/
theorem project_basis_width (p Q D I : PTm n) (hQ : Γ ⊢[PRAAx] le two Q) (hID : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] inst2 projectBody (basis Q D I) (pairT p I) ≐ coeffZero p I := by
  refine (project_body p I _).eqTrans ?_
  rw [CoordinateCoefficients.coordinate_zero]
  refine packed_vectors_eq_of_entries _ _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hQ,hID] using [HeckeColengthResidueSums.subst_scalarVector,subst_basis,subst_entry,
    subst_digitRows]
  ipra_scope l sh Δ shifting [p,Q,D,I]
  have z0 := zero_coordinates_at _ _ _ (packed_zero_coordinates p' I') hl
  have e0 : Δ ⊢[PRAAx] entry (basis Q' D' I') l ≐ zero :=
    (basis_at Q' D' I' l hQ (lt_of_lt_of_le hl hID)).eqTrans (eqb_zero_of_lt hl)
  refine (HeckeColengthResidueSums.scalar_vector_at _ _ _ _ _ hl).eqTrans ?_
  exact (congrAp2 remF ((congrMul (.eqRefl one) e0).eqTrans (mul_zero one)) (.eqRefl _)).eqTrans
    ((rem_zero _).eqTrans z0.eqSymm)

/-- The multiplier `(−b)·X^I` of the weighted packet with unit `−j²`, `j·b ≡ 1`. -/
theorem ramified_multiplier (p q I S b j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hdiv : Γ ⊢[PRAAx] dvd p q)
    (hI : Γ ⊢[PRAAx] le two I) (inv : Γ ⊢[PRAAx] rem (j * b) q ≐ one) :
    let D := I + I
    let u := pred q * (j * j)
    let R := weightedRoot q p u
    let P := coeffScale q D (pred q * b) (generatorPower q D R S I)
    Γ ⊢[PRAAx] coeffMul q D R S (coeffUnit q D R S) P ≐ P ⋏
      coeffMul q D R S P P ≐ coeffScale q D (pred q) (coeffScalar q D R S p) ⋏
      coeffHom projectBody q D R S p I zero zero (pairT p I) ⋏
      inst2 projectBody P (pairT p I) ≐ coeffZero p I ⋏
      coeffPower p I zero zero (basis p I one) (pw p D) ≐ coeffZero p I := by
  intro D u R P
  have pos := le_trans Common.one_le_two hp
  have qpos := le_trans Common.one_le_two hq
  have hMq := Common.pos_of_one_le qpos
  have hI1 := le_trans Common.one_le_two hI
  have hID : Γ ⊢[PRAAx] le I D := le_add_right I I
  have hD2 : Γ ⊢[PRAAx] le two D := le_trans hI hID
  have hD1 := le_trans Common.one_le_two hD2
  have hIlt : Γ ⊢[PRAAx] lt I D := le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add (le_refl I) hI1)
  have hR : Γ ⊢[PRAAx] lt R (pw q D) := weighted_root_lt q p D u qpos hD1
  have hU0 : Γ ⊢[PRAAx] lt zero (pw p I) := pw_one_le pos I
  let U := coeffUnit q D R S
  let G := generatorPower q D R S I
  have Gb : Γ ⊢[PRAAx] G ≐ basis q D I := generator_power q D R S I hq hD2 hR hIlt
  -- `X^I` is fixed by the unit
  have Is : Γ ⊢[PRAAx] I ≐ succ (pred I) := Common.pos_of_one_le hI1
  have Gprod : Γ ⊢[PRAAx] G ≐ coeffMul q D R S (coeffPower q D R S (basis q D one) (pred I)) (basis q D one) :=
    (coeff_power_congr q D R S (.eqRefl _) Is).eqTrans (coeff_power_succ q D R S (basis q D one) (pred I))
  have Gfix : Γ ⊢[PRAAx] coeffMul q D R S U G ≐ G :=
    (monic_unit_action q D R S G hq hD1 hR).eqTrans
      ((scalar_right_congr q D one Gprod).eqTrans ((one_product q D R S _ _ qpos).eqTrans Gprod.eqSymm))
  have Pfix : Γ ⊢[PRAAx] coeffMul q D R S U P ≐ P :=
    (coeff_scalar_right q D R S (pred q * b) U G qpos hD1).eqTrans (scalar_right_congr q D _ Gfix)
  -- the square
  have GG : Γ ⊢[PRAAx] coeffMul q D R S G G ≐ coeffScale q D (p * u) U :=
    (coeff_power_add q D R S (basis q D one) I I hq hD1 hR).eqSymm.eqTrans
      ((MonicCoefficients.weighted_root_power q p D S u hq hD2).eqTrans (Coefficients.scale_mul q D p u U qpos))
  have PP : Γ ⊢[PRAAx] coeffMul q D R S P P ≐
      coeffScale q D (((pred q * b) * (pred q * b)) * (p * u)) U :=
    (coeff_scalar_left q D R S (pred q * b) G P qpos).eqTrans
      ((scalar_right_congr q D _ (coeff_scalar_right q D R S (pred q * b) G G qpos hD1)).eqTrans
        ((Coefficients.scale_mul q D _ _ _ qpos).eqTrans
          ((scalar_right_congr q D _ GG).eqTrans (Coefficients.scale_mul q D _ _ U qpos))))
  have nn : Γ ⊢[PRAAx] rem (pred q * pred q) q ≐ rem one q :=
    (pred_square_rem q hq).eqTrans (Division.div_mod_of_lt hMq hq).andE₂.eqSymm
  have jb : Γ ⊢[PRAAx] rem (j * b) q ≐ rem one q := inv.eqTrans (Division.div_mod_of_lt hMq hq).andE₂.eqSymm
  have cong : Γ ⊢[PRAAx] rem (((pred q * b) * (pred q * b)) * (p * u)) q ≐ rem (pred q * p) q :=
    (congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] ((pred q * b) * (pred q * b)) * (p * (pred q * (j * j))) ≐
        (pred q * pred q) * (((j * b) * (j * b)) * (pred q * p))) (.eqRefl q)).eqTrans
      ((rem_mul_congr hMq nn (rem_mul_congr hMq (rem_mul_congr hMq jb jb)
        (.eqRefl (rem (pred q * p) q)))).eqTrans
        (congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] one * ((one * one) * (pred q * p)) ≐ pred q * p) (.eqRefl q)))
  have sqP : Γ ⊢[PRAAx] coeffMul q D R S P P ≐ coeffScale q D (pred q) (coeffScalar q D R S p) :=
    PP.eqTrans ((scale_of_rem q D _ _ U qpos cong).eqTrans (Coefficients.scale_mul q D (pred q) p U qpos).eqSymm)
  -- the projection
  have homI : Γ ⊢[PRAAx] coeffHom projectBody q D R S p I zero zero (pairT p I) :=
    projection_hom p q D I R S zero hp hq hdiv hI1 hID hR (weighted_root_low q p I u pos qpos hdiv)
  have nat := hom_nat_scale_of_coeff_hom projectBody q D R S p I zero zero (pairT p I) qpos pos homI
  have Gnull : Γ ⊢[PRAAx] inst2 projectBody G (pairT p I) ≐ coeffZero p I :=
    (congrInst2 projectBody Gb (.eqRefl _)).eqTrans (project_basis_width p q D I hq hID)
  have null : Γ ⊢[PRAAx] inst2 projectBody P (pairT p I) ≐ coeffZero p I :=
    (coeff_map_scale projectBody q D p I (pairT p I) _ _ G
      (hom_nat_scale_at projectBody q D p I (pairT p I) _ nat)).eqTrans
      ((scalar_right_congr p I _ Gnull).eqTrans (Coefficients.scalar_zero_vec p I _))
  have hm : Γ ⊢[PRAAx] le D (pw p D) := le_trans (le_of_lt (OrdinaryRing.lt_pw_two_self D)) (pw_le_pw D hp)
  have nil := weighted_generator_nilpotent p q D I S u zero zero (pw p D) hp hq hdiv hD2 hI1 hID hU0 homI hm
  exact .andI Pfix (.andI sqP (.andI homI (.andI null nil)))

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
/-- The product form `X^I·(−(b·1))` of the multiplier equals its scalar form. -/
theorem ramified_product_form (q D R S I b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (Gfix : Γ ⊢[PRAAx] coeffMul q D R S (coeffUnit q D R S) (generatorPower q D R S I) ≐
      generatorPower q D R S I) :
    Γ ⊢[PRAAx] coeffMul q D R S (generatorPower q D R S I)
        (coeffScale q D (pred q) (coeffScalar q D R S b)) ≐
      coeffScale q D (pred q * b) (generatorPower q D R S I) := by
  have qpos := le_trans Common.one_le_two hq
  let G := generatorPower q D R S I
  let U := coeffUnit q D R S
  have GU : Γ ⊢[PRAAx] coeffMul q D R S G U ≐ G := (coeff_mul_comm q D R S G U qpos hD).eqTrans Gfix
  exact (coeff_scalar_right q D R S (pred q) G (coeffScalar q D R S b) qpos hD).eqTrans
    ((scalar_right_congr q D (pred q) ((coeff_scalar_right q D R S b G U qpos hD).eqTrans
      (scalar_right_congr q D b GU))).eqTrans (Coefficients.scale_mul q D (pred q) b G qpos))

#print axioms project_basis_width
#print axioms ramified_multiplier
#print axioms ramified_product_form

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
