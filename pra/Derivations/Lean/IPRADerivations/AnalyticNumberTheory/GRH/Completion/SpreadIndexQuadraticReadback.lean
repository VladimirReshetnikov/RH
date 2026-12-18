import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexQuadraticPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceExactLabel

/-! # Read Gaussian rationals from the positive imaginary root

Choose the label once, using the exact root i on the reference grid.
The unscaled target at an address then differs from its encoded
Gaussian rational by at most 1/D at the computed mesh. The partner
at that label represents its exact conjugate. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianArctangentCayleyValues (imaginaryPoint right_endpoint unit_bound)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalCartesian (conjugate subst_imaginaryPoint)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (horner_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left)
open GaussianReciprocalHorner (qadd_zero_right)
open GaussianTranslatedNonconstant (recode)
open RationalCartesianPolynomial (code code_value)
open RationalGaussianQuadratic (modulus reflection reflection_value subst_modulus)
open TerminalLatticeCyclic (scale_positive)
open TerminalLatticeSource (accuracy radius radius_one exactLabel exact_label exact_observed exact_value)
open TerminalGeneratorReadback (value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L P u j D q : PTm n}

def gaussianLabel : PTm n := exactLabel modulus two imaginaryPoint
def quadraticCost (P D : PTm n) := accuracy (Pairing.coeffs P two) (radius modulus two) D

ipra_subst gaussianLabel [TerminalLatticeSource.subst_exactLabel,subst_modulus,subst_imaginaryPoint]
ipra_subst quadraticCost [TerminalLatticeSource.subst_accuracy,TerminalLatticeSource.subst_radius,
  Pairing.subst_coeffs,subst_modulus]

theorem imaginary_bound : Γ ⊢[PRAAx] bounded (imaginaryPoint : PTm n) (radius modulus two) one :=
  bounded_radius_mono_one (radius_one _ _)
    (bound_congr (right_endpoint one (le_refl one)) (.eqRefl _) (.eqRefl _)
      (unit_bound one one (le_refl one)))

theorem gaussian_label : Γ ⊢[PRAAx] lt gaussianLabel two :=
  (exact_label Common.one_le_two imaginary_bound RationalGaussianQuadratic.root).andE₁

theorem gaussian_root (u : PTm n) :
    Γ ⊢[PRAAx] distanceBounded imaginaryPoint (Pairing.root modulus two u gaussianLabel)
      one (TerminalLatticeSource.anchor modulus two + u) :=
  exact_observed u Common.one_le_two quadratic_rank imaginary_bound RationalGaussianQuadratic.root

theorem gaussian_certified : Γ ⊢[PRAAx] Pairing.certified modulus reflection two gaussianLabel :=
  Pairing.quadratic_certified gaussian_label

theorem quadratic_readback (e : Γ ⊢[PRAAx] polynomial L j ≐ P)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le (quadraticCost P D) u) :
    Γ ⊢[PRAAx] distanceBounded (evaluation (pool modulus two L u) two gaussianLabel j)
      (value P two imaginaryPoint) one D := by
  have h : Γ ⊢[PRAAx] get (pool modulus two L u) j ≐ samples modulus P two u := by
    refine (pool_at _ _ _ _ _).eqTrans ?_
    change Γ ⊢[PRAAx] samples modulus (polynomial L j) two u ≐ _
    ipra_rw [e] using [subst_samples]
  have r := (target_congr two gaussianLabel h).eqTrans
    (unscaled _ _ _ _ _ (scale_positive _ _ _) gaussian_label)
  exact distance_congr r.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (exact_value _ u Common.one_le_two quadratic_rank imaginary_bound RationalGaussianQuadratic.root hd hu)

theorem gaussian_readback (e : Γ ⊢[PRAAx] polynomial L j ≐ code q)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le (quadraticCost (code q) D) u) :
    Γ ⊢[PRAAx] distanceBounded (evaluation (pool modulus two L u) two gaussianLabel j)
      (recode q) one D :=
  distance_congr (.eqRefl _) (code_value q) (.eqRefl _) (.eqRefl _) (quadratic_readback e hd hu)

theorem quadratic_partner (P : PTm n) : Γ ⊢[PRAAx]
    value (Pairing.partner modulus reflection P two) two imaginaryPoint ≐
      point (value P two imaginaryPoint) := by
  let z := imaginaryPoint (n := n)
  have c := (reflection_value (Γ := Γ) z).eqTrans conjugate.eqSymm
  have e := (Pairing.point_value (Γ := Γ) P two z).eqTrans (evaluate_congr (.eqRefl _) c.eqSymm)
  exact (e.eqTrans ((Pairing.division _ _ _ _ _ Common.one_le_two).eqTrans
    ((qadd_congr (.eqRefl _) ((qmul_congr RationalGaussianQuadratic.root (.eqRefl _)).eqTrans
      (qmul_zero_left _))).eqTrans (qadd_zero_right _ (horner_canonical _ _ _))))).eqSymm

theorem gaussian_partner_readback
    (e : Γ ⊢[PRAAx] polynomial L j ≐ Pairing.partner modulus reflection (code q) two)
    (hd : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] le (quadraticCost (Pairing.partner modulus reflection (code q) two) D) u) :
    Γ ⊢[PRAAx] distanceBounded (evaluation (pool modulus two L u) two gaussianLabel j)
      (point (recode q)) one D :=
  distance_congr (.eqRefl _) ((quadratic_partner _).eqTrans (point_congr (code_value q)))
    (.eqRefl _) (.eqRefl _) (quadratic_readback e hd hu)

#print axioms gaussian_label
#print axioms gaussian_root
#print axioms gaussian_certified
#print axioms gaussian_readback
#print axioms gaussian_partner_readback

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
