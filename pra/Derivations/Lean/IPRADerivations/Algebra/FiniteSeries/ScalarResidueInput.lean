import IPRADerivations.Algebra.FiniteAlgebra.ResidueProjectionScale
import IPRADerivations.Algebra.FiniteSeries.ScalarCoefficient
import IPRADerivations.Algebra.FiniteSeries.CoordinateCoefficients

/-! # From the projected action coefficient to the input test

Compare all residue coordinates to recover equality after scaling
by p^(k−1). The rescaling gap then gives the input row directly. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSums (scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_input_of_projection (p k F R S d I T g B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hd : Γ ⊢[PRAAx] le one d) (width : Γ ⊢[PRAAx] le two I)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (succ d) T one)
    (tan : Γ ⊢[PRAAx] entry T one ≐ coeffScalar (pw p k) F R S p)
    (div : Γ ⊢[PRAAx] jetDivisible (pw p k) F p (succ d) T)
    (supp : Γ ⊢[PRAAx] congruenceSupport (pw p k) F (succ d) I one T)
    (eq : let q := pw p k
      Γ ⊢[PRAAx] jetRescale q F R S (succ d) (coeffScalar q F R S p) T ≐ evalJet q F R S d (succ d) T g)
    (norm : ∀ A : PTm n, let q := pw p k
      Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) A ≐ coeffScale q F one A)
    (hm : Γ ⊢[PRAAx] lt (succ I) (succ d)) (prec : Γ ⊢[PRAAx] lt (succ I) k)
    (row : Γ ⊢[PRAAx] scalarVector p F one (entry g (succ I)) ≐ scalarVector p F one B) :
    Γ ⊢[PRAAx] scalarInputTest p k F (succ I) T B := by
  have pos := le_trans Common.one_le_two hp
  have hk := lt_of_le_of_lt (zero_le _) prec
  have split := (congrAp2 powF (Common.pos_of_one_le hk) (.eqRefl p)).eqTrans (pw_succ _ _)
  have high := FiniteAlgebra.scale_of_project_eq p (pw p k) (pw p (pred k)) F _ _
    pos (le_trans Common.one_le_two hq) split row
  have gap := scalar_rescale_gap (pw p k) F R S p d I T g hq hF hR hd width low tan div supp eq hm norm
  have zeroRow := coeff_row_of_gap _ _ _ _ _ _ hp prec (jet_divisible_at _ _ _ _ _ _ div hm) gap
  refine (add_comm_vec _ _ _ _).eqTrans (Prf.eqTrans ?_ zeroRow.eqSymm)
  refine sum_congr _ _ ?_ (.eqRefl _)
  rw [coordinate_scale, coordinate_scale]
  exact high.eqSymm

#print axioms scalar_input_of_projection

end LeanProofs.IPRA.Algebra.FiniteSeries
