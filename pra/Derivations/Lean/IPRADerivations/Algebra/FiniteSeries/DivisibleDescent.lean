import IPRADerivations.Algebra.FiniteSeries.DilationDescent
import IPRADerivations.Algebra.FiniteSeries.JetDivisibility
import IPRADerivations.Algebra.FiniteSeries.ProjectedScalars
import IPRADerivations.Algebra.FiniteSeries.Frobenius
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OrderPower
import IPRADerivations.Algebra.FiniteSeries.CoordinateQuotient

/-! # Divisibility by `p` descends along a coefficient retraction

Let `f` be a coefficient map with a retraction `g` that respects scaling by
natural numbers (`coeffRetraction`, `homNatScale`: the last two parts of
`splitCoeffMap`). If the image `f(e)` of a reduced coefficient `e` is a
multiple of `p`, so is `e` (`divisible_descent`): `e = g(f(e)) = g(p·V) =
p·g(V)`.

A multiple of `p` has zero reduction modulo `p` (`project_divisible_zero`),
and a reduced coefficient whose coordinates vanish modulo `p` is `p` times
its coordinate quotient (`divisible_of_project_zero`). Together the three
statements move the vanishing of a reduced series from a coefficient
extension back to the base packet. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- If `f(e)` is a multiple of `p` and `g` retracts `f` and respects natural scaling, `e` is a
multiple of `p`. -/
theorem divisible_descent (f g : PTm 2) (q F J x y p e : PTm n)
    (ret : Γ ⊢[PRAAx] coeffRetraction f g q F x y)
    (scal : Γ ⊢[PRAAx] homNatScale g q J q F y)
    (fixed : Γ ⊢[PRAAx] coeffScale q F one e ≐ e)
    (div : Γ ⊢[PRAAx] coeffDivisible q J p (inst2 f e x)) :
    Γ ⊢[PRAAx] coeffDivisible q F p e := by
  unfold coeffDivisible at div
  ipra_obtain row := div with [ret,scal,fixed] using [subst_inst2,subst_coeffScale,
    subst_coeffRetraction,subst_homNatScale,subst_coeffDivisible]
  exact coeff_divisible_of_scale _ _ _ _ _
    ((coeff_retraction_at f g _ _ _ _ _ ret fixed).eqSymm.eqTrans
      ((congrInst2 g row (.eqRefl _)).eqTrans
        (coeff_map_scale g _ _ _ _ _ _ _ _ (hom_nat_scale_at g _ _ _ _ _ _ scal))))

/-- `p·V` reduces to zero modulo `p`. -/
theorem project_multiple_zero [CoordinateCoefficients] [ModularCoefficients] (p Q D I A V : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hdiv : Γ ⊢[PRAAx] dvd p Q) (hD : Γ ⊢[PRAAx] le I D)
    (row : Γ ⊢[PRAAx] A ≐ coeffScale Q D p V) :
    Γ ⊢[PRAAx] inst2 projectBody A (pairT p I) ≐ coeffZero p I := by
  have pos := le_trans Common.one_le_two hp
  have sc := project_scale_residues p Q D I p p pos hQ hdiv hD (.eqRefl _)
  refine (congrInst2 projectBody row (.eqRefl _)).eqTrans
    ((coeff_map_scale projectBody Q D p I (pairT p I) p p V sc).eqTrans ?_)
  exact ModularCoefficients.coeff_scale_dvd p I p _ pos (OrderPower.rem_self_eq hp)

/-- A multiple of `p` reduces to zero modulo `p`. -/
theorem project_divisible_zero [CoordinateCoefficients] [ModularCoefficients] (p Q D I A : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hdiv : Γ ⊢[PRAAx] dvd p Q) (hD : Γ ⊢[PRAAx] le I D)
    (div : Γ ⊢[PRAAx] coeffDivisible Q D p A) :
    Γ ⊢[PRAAx] inst2 projectBody A (pairT p I) ≐ coeffZero p I := by
  unfold coeffDivisible at div
  ipra_obtain row := div with [hp,hQ,hdiv,hD] using [subst_inst2,subst_coeffScale,subst_coeffZero,dvd,rem]
  exact project_multiple_zero _ _ _ _ _ _ hp hQ hdiv hD row

/-- A reduced vector whose coordinates vanish modulo `p` is `p` times its coordinate quotient. -/
theorem divisible_of_project_zero [CoordinateCoefficients] (p q F A : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A)
    (hz : Γ ⊢[PRAAx] HeckeColengthResidueSums.scalarVector p F one A ≐ coeffZero p F) :
    Γ ⊢[PRAAx] coeffDivisible q F p A := by
  refine coeff_divisible_of_scale q F p A (coordQuotient p F A) (hA.eqSymm.eqTrans ?_)
  rw [CoordinateCoefficients.coordinate_scale, CoordinateCoefficients.coordinate_scale]
  rw [CoordinateCoefficients.coordinate_zero] at hz
  refine packed_vectors_eq_of_entries _ _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,hz] using [HeckeColengthResidueSums.subst_scalarVector,subst_coordQuotient,subst_entry,
    subst_digitRows]
  ipra_scope l sh Δ shifting [p,q,F,A]
  have z0 := zero_coordinates_at _ _ _ (packed_zero_coordinates p' F') hl
  have rz : Δ ⊢[PRAAx] rem (one * entry A' l) p' ≐ zero :=
    (HeckeColengthResidueSums.scalar_vector_at _ _ _ _ _ hl).eqSymm.eqTrans ((entry_congr hz (.eqRefl _)).eqTrans z0)
  have pos := Common.pos_of_one_le hp
  have dm := (div_mod_at (x := entry A' l) pos).andE₁
  have r0 : Δ ⊢[PRAAx] rem (entry A' l) p' ≐ zero :=
    (congrAp2 remF (one_mul _).eqSymm (.eqRefl _)).eqTrans rz
  have split : Δ ⊢[PRAAx] one * entry A' l ≐ p' * quo (entry A' l) p' :=
    (one_mul _).eqTrans (dm.eqTrans ((congrAdd (.eqRefl _) r0).eqTrans (add_zero _)))
  refine (HeckeColengthResidueSums.scalar_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (HeckeColengthResidueSums.scalar_vector_at _ _ _ _ _ hl).eqSymm)
  exact (congrAp2 remF split (.eqRefl _)).eqTrans
    (congrAp2 remF (congrMul (.eqRefl _) (coord_quotient_at _ _ _ _ hl)) (.eqRefl _)).eqSymm

#print axioms divisible_descent
#print axioms divisible_of_project_zero
#print axioms project_multiple_zero
#print axioms project_divisible_zero

end LeanProofs.IPRA.Algebra.FiniteSeries
