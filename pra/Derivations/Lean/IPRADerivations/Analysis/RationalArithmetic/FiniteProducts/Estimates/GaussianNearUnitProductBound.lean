import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteUpperProduct
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic

/-! A common local tolerance controls the entire sampled Euler factor
product. If all N factors lie within E/D of the unit disk, the
condition 3 N E ≤ D keeps the product in the disk of radius 3/2. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerProductPerturbation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalFiniteUpperProduct (factorsBounded uniform_product_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def envelope (k D E : PTm n) : Fm PTm n :=
  le (pw (D+E) k*D) (pw D k*D+k*E*pw (D+E) k)

ipra_subst envelope

private theorem envelope_step (k D E : PTm n) (ih : Γ ⊢[PRAAx] envelope k D E) :
    Γ ⊢[PRAAx] envelope (succ k) D E := by
  let Y := pw (D+E) k
  let Z := pw D k
  have left : Γ ⊢[PRAAx] le ((Y*(D+E))*D) (Z*D*D+(succ k*E*Y)*D) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right (Y*D*E) (mul_le_mul_right D ih))
  have right := add_le_add_left (Γ := Γ) (Z*D*D) (mul_le_mul_left (succ k*E*Y) (le_add_right D E))
  exact le_congr (congrMul (pw_succ (D+E) k).eqSymm (.eqRefl D))
    (congrAdd (congrMul (pw_succ D k).eqSymm (.eqRefl D))
      ((mul_assoc _ _ _).eqTrans (congrMul (.eqRefl (succ k*E)) (pw_succ (D+E) k).eqSymm)))
    (le_trans left right)

private theorem power_envelope (N D E : PTm n) : Γ ⊢[PRAAx] envelope N D E := by
  have all : Γ ⊢[PRAAx] .all (envelope (var 0) (Syn.shift D) (Syn.shift E)) := by
    ipra_qfind (le_QF _ _) [subst_envelope]
    · have e := congrMul (pw_zero (Γ := Γ) (D+E)) (.eqRefl D)
      have z := congrMul (pw_zero (Γ := Γ) D) (.eqRefl D)
      exact le_congr e.eqSymm ((congrAdd z (by ipra_ring)).eqTrans (add_zero _)).eqSymm
        (le_refl (one*D))
    · exact envelope_step _ _ _ Prf.hyp0
  simpa only [subst_envelope,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE N

/-- Denominator-cleared bound for an arbitrary number of equal
fractional perturbations. It includes E=0 and the empty product. -/
theorem three_halves_power (N D E : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hpay : Γ ⊢[PRAAx] le (num 3*N*E) D) :
    Γ ⊢[PRAAx] le (two*pw (D+E) N) (num 3*pw D N) := by
  let Y := pw (D+E) N
  let Z := pw D N
  have core := mul_le_mul_left (num 3) (power_envelope (Γ := Γ) N D E)
  have paid := add_le_add_left (num 3*(Z*D)) (mul_le_mul_right Y hpay)
  have pass : Γ ⊢[PRAAx] le (num 3*(Y*D)) (num 3*(Z*D)+D*Y) :=
    le_trans core (le_congr (by ipra_ring) (.eqRefl _) paid)
  exact Common.mul_cancel_le hD (le_of_add_le_add_right (c := D*Y)
    (le_congr (by ipra_ring) (by ipra_ring) pass))

/-- Apply the power bound directly to the original product of
rational Gaussian factors, retaining every position in the list. -/
theorem product_bound (f : PTm 2) (N x D E : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hpay : Γ ⊢[PRAAx] le (num 3*N*E) D)
    (rows : Γ ⊢[PRAAx] factorsBounded f N x (D+E) D) :
    Γ ⊢[PRAAx] bounded (qprod f N x) (num 3) two :=
  GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ (pw_one_le hD N) Common.one_le_two
    (le_congr (mul_comm two _) (.eqRefl _) (three_halves_power N D E hD hpay))
    (uniform_product_bound f N x (D+E) D hD rows)

def nearUnitRows (f ref : PTm 2) (N x y D E : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    (bounded (inst2 ref (var 0) (Syn.shift y)) one one ⋏
      distanceBounded (inst2 f (var 0) (Syn.shift x)) (inst2 ref (var 0) (Syn.shift y)) (Syn.shift E) (Syn.shift D)))

theorem product_bound_of_near_unit (f ref : PTm 2) (N x y D E : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hpay : Γ ⊢[PRAAx] le (num 3*N*E) D)
    (h : Γ ⊢[PRAAx] nearUnitRows f ref N x y D E) :
    Γ ⊢[PRAAx] bounded (qprod f N x) (num 3) two := by
  apply product_bound f N x D E hD hpay
  refine .allI (.impI ?_)
  have rows := Prf.impE h.allOpen.wk Prf.hyp0
  have d := (Order.shift_one_le hD).wk (ψ := lt (var 0) (Syn.shift N))
  have cap := GaussianReconstructionRoots.norm_from_distance _ _ _ _ _ _ d (le_refl _) rows.andE₂ rows.andE₁
  simpa only [Syn.shift,PTm.subst_add] using
    GaussianRationalReciprocal.bound_congr (.eqRefl _) (show _ ⊢[PRAAx] _ ≐ Syn.shift D+Syn.shift E by ipra_ring)
      ((mul_comm (Syn.shift D) one).eqTrans (one_mul _)) cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerProductPerturbation
