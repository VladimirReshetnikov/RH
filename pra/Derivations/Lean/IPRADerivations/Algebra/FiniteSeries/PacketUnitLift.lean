import IPRADerivations.Algebra.FiniteSeries.UnitLift
import IPRADerivations.Algebra.FiniteSeries.ResidueKernel
import IPRADerivations.Algebra.FiniteSeries.TowerKernelJet
import IPRADerivations.Algebra.FiniteSeries.TowerScalarUnit
import IPRADerivations.Algebra.FiniteSeries.ExactQuotient
import IPRADerivations.Algebra.FiniteSeries.PackedMonicProjection

/-! # Units of a monic packet from units modulo `p`

Let `(q, F, R, S)` be a monic packet and `p ∣ q` with `q ∣ p^k`. Reduction
modulo `p` (`projectBody`) is a coefficient homomorphism to the packet
`(p, F, R′, t)` (`full_hom`).

* `vector_multiple_of_residue_zero`: a reduced vector that vanishes modulo `p`
  is `p` times its coordinatewise quotient.
* `packet_unit_lift`: if the reductions of `c` and `w` are inverse modulo `p`,
  then `c` is a unit, with inverse `w·(1 + n + ⋯ + n^(k−1))`, `n = p·h`, where
  `h` is the coordinatewise quotient of `1 − c·w` by `p`.

The packet is arbitrary: this is the unramified direction (the nilpotent is
`p`). `tower_unit_lift` is the other direction, where the nilpotent is the
parameter `X`. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (quotientVector subst_quotientVector residueRelation)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_at)
open MonicCoefficients (monic_unit_action)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] [MonicCoefficients] in
/-- A reduced vector that vanishes modulo `p` is `p` times its coordinatewise quotient. -/
theorem vector_multiple_of_residue_zero (p q F d : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q)
    (red : Γ ⊢[PRAAx] coeffScale q F one d ≐ d)
    (h : Γ ⊢[PRAAx] coeffScale p F one d ≐ coeffZero p F) :
    Γ ⊢[PRAAx] coeffScale q F p (quotientVector p F d) ≐ d := by
  refine exact_quotient q F p d hp red ?_
  ipra_enter [hi] with [hp,hq,hd,red,h] using [subst_coeffScale,subst_coeffZero]
  have dv := divisible_of_residue_zero _ _ _ _ (var 0) hp hq hd h hi
  rw [CoordinateCoefficients.coordinate_scale] at red
  exact dvd_congr (entry_congr red (.eqRefl _)) dv

variable [PackedMonicCoefficients]

/-- An element of a monic packet whose reduction modulo `p` is invertible is a unit. -/
theorem packet_unit_lift (p q k F R S t c w : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hpk : Γ ⊢[PRAAx] dvd q (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (resid : Γ ⊢[PRAAx] coeffMul p F (residueRelation q p F R) t
        (inst2 projectBody c (pairT p F)) (inst2 projectBody w (pairT p F)) ≐
      coeffUnit p F (residueRelation q p F R) t) :
    let d := coeffSub q F (coeffUnit q F R S) (coeffMul q F R S c w)
    Γ ⊢[PRAAx] coeffMul q F R S c
      (coeffMul q F R S w (geometric q F R S (coeffScale q F p (quotientVector p F d)) k)) ≐
        coeffUnit q F R S := by
  intro d
  have posq := le_trans Common.one_le_two hq
  have posp := le_trans Common.one_le_two hp
  let r := residueRelation q p F R
  have hr : Γ ⊢[PRAAx] lt r (pw p F) :=
    LeanProofs.IPRA.Algebra.FiniteAlgebra.residue_relation_lt _ _ _ _ posp
  have hom : Γ ⊢[PRAAx] coeffHom projectBody q F R S p F r t (pairT p F) :=
    PackedMonicCoefficients.full_hom q p F R S t hq hp hd hF hR
  have same : Γ ⊢[PRAAx] inst2 projectBody (coeffUnit q F R S) (pairT p F) ≐
      inst2 projectBody (coeffMul q F R S c w) (pairT p F) :=
    hom.andE₂.andE₁.eqTrans (resid.eqSymm.eqTrans (coeff_map_mul _ q F R S p F r t (pairT p F) c w hom).eqSymm)
  have hz : Γ ⊢[PRAAx] inst2 projectBody d (pairT p F) ≐ coeffZero p F :=
    coeff_map_difference _ p q F R S F r t (pairT p F) _ _ hp hq (pred_rem_of_dvd p q posp posq hd)
      hF hR hF hr hom same
  have zeroP : Γ ⊢[PRAAx] coeffScale p F one d ≐ coeffZero p F := by
    rw [CoordinateCoefficients.coordinate_scale]
    exact (project_body p F d).eqSymm.eqTrans hz
  have redd : Γ ⊢[PRAAx] coeffScale q F one d ≐ d := coeff_add_reduced_any q F _ _ posq
  have mult := vector_multiple_of_residue_zero p q F d posp posq hd redd zeroP
  have defect := defect_of_difference q F R S c w (coeffScale q F p (quotientVector p F d)) posq
    (unit_reduced q F R S hq hF hR) (coeff_scale_one_scale q F p _ posq) mult.eqSymm
  exact unit_lift_scaled q F R S c w p (quotientVector p F d) k hq hF hR hpk defect

#print axioms vector_multiple_of_residue_zero
#print axioms packet_unit_lift

end LeanProofs.IPRA.Algebra.FiniteSeries
