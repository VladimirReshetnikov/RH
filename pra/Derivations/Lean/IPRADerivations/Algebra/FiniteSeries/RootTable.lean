import IPRADerivations.Algebra.FiniteSeries.CharacterOrthogonality

/-! # Evaluation points from powers of one root and the normalization of a scaled row -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def pointBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := sndT (var 1)
  coeffPower (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (entry (sndT c) (var 0))

def pointTable (p F R S t Z K : PTm n) :=
  sequence pointBody t (pairT (pairT (pairT p F) (pairT R S)) (pairT Z K))
omit [Coefficients] in
ipra_subst pointTable [subst_sequence]

theorem point_table_at (p F R S t Z K j : PTm n) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] entry (pointTable p F R S t Z K) j ≐ coeffPower p F R S Z (entry K j) := by
  refine (sequence_decode pointBody hj).eqTrans ?_
  ipra_eval [pointBody,subst_coeffPower,subst_entry]

/-- A power includes the leading unit of the product fold. Apply the
normalization hypothesis before collapsing that unit against itself. -/
theorem root_normalization (p F R S m U a : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hu : Γ ⊢[PRAAx] coeffMul p F R S (coeffScale p F (m*a) U) U ≐ coeffUnit p F R S) :
    Γ ⊢[PRAAx] coeffScale p F (m*a) (coeffPower p F R S U two) ≐ coeffUnit p F R S := by
  have pos := le_trans Common.one_le_two hp
  refine (scalar_right_congr _ _ _ (coeff_power_square _ _ _ _ _ hp hF hR)).eqTrans ?_
  refine (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqSymm.eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) ((coeff_scalar_left _ _ _ _ _ _ _ pos).eqSymm.eqTrans hu)).eqTrans
    (unit_square _ _ _ _ hp hF hR)

#print axioms subst_pointTable
#print axioms point_table_at
#print axioms root_normalization

end LeanProofs.IPRA.Algebra.FiniteSeries
