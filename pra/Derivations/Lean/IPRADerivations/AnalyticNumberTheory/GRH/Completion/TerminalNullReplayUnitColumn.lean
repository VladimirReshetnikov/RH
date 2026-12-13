import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitGrid

/-! Each source column contains one basis vector. Evaluate it before
multiplication by the source power and exchange the two finite sums. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector coordinate_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at scalar_vector_coordinates)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (address subst_address address_lt volume subst_volume)
open Primes (prime)
open Fermat (subst_prime)
open ReplayLinear (unitDirections unitValues labelsBounded unitData subst_unitData unitBody unitSum unit_body_at)
open MinorSubst (powerSites subst_powerSites)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFubini (rowBody columnBody row_entry column_entry rowSumBody columnSumBody
  row_sum_at column_sum_at rowFirst columnFirst)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open RationalGaussianRealPart (embedBody)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def visibleMonomial : PTm 2 := embedBody (natCode (VectorGrid.monomial coefficient))

theorem visible_monomial (A t l : PTm n) :
    Γ ⊢[PRAAx] inst2 visibleMonomial l (pairT t A) ≐
      qmul (visibleNat (pw t l)) (visibleNat (entry A l)) := by
  unfold visibleMonomial
  rw [visible_body_at]
  exact (visible_congr (value_at A t l)).eqTrans ((visible_mul _ _).eqTrans (qmul_commutative _ _))

theorem grid_basis (E : PTm 2) (x t A i F l a : PTm n) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] inst3 (powerGrid E) l a (unitData x t A i) ≐
      qmul (cell A i a) (inst2 visibleMonomial l (pairT t (coordinateVector F (inst2 E a x)))) := by
  refine (power_grid_at E x t A i l a).eqTrans ((qmul_associative _ _ _).eqSymm.eqTrans ?_)
  refine (qmul_commutative _ _).eqTrans (qmul_congr (.eqRefl _) ?_)
  exact ((visible_monomial _ _ _).eqTrans (qmul_congr (.eqRefl _)
    (visible_congr (coordinate_vector_at _ _ _ hl)))).eqSymm

theorem power_column (E : PTm 2) (x t A i F a : PTm n)
    (he : Γ ⊢[PRAAx] lt (inst2 E a x) F) :
    Γ ⊢[PRAAx] inst2 (columnSumBody (powerGrid E)) a (pairT F (unitData x t A i)) ≐
      inst2 (powerBody E) a (unitData x t A i) := by
  refine (column_sum_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (power_body_at E x t A i a).eqSymm)
  refine Prf.eqTrans ?_ (qmul_commutative _ _)
  have eq := (visible_sum (VectorGrid.monomial coefficient) F
    (pairT t (coordinateVector F (inst2 E a x)))).eqSymm.eqTrans
    (visible_congr (value_basis _ _ _ he))
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) eq)
  refine Prf.eqTrans ?_ (sum_multiply visibleMonomial (cell A i a) F
    (pairT t (coordinateVector F (inst2 E a x))))
  refine GaussianRationalFiniteSum.sum_congr_bounded (columnBody (powerGrid E)) _ _ _ _ ?_
  ipra_enter [hl] using [subst_pairT,subst_unitData,subst_cell,subst_inst2,subst_coordinateVector]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ?_
  exact (grid_basis E _ _ _ _ _ _ _ hl).eqTrans (multiply_body_at _ _ _ _).eqSymm

theorem power_exchange (E : PTm 2) (F m Y k x t A i : PTm n)
    (rows : Γ ⊢[PRAAx] unitDirections E F m Y k x) :
    Γ ⊢[PRAAx] rowFirst (powerGrid E) F m (unitData x t A i) ≐ powerSum E m x t A i := by
  refine (GaussianRationalFubini.fubini _ _ _ _).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded (columnSumBody (powerGrid E))
    (powerBody E) m (pairT F (unitData x t A i)) (unitData x t A i) ?_
  ipra_enter [ha] using [subst_pairT,subst_unitData]
  rw [← GaussianRationalFubini.column_sum_body_at]
  exact power_column E _ _ _ _ _ _ (rows.allOpen.wk.impE ha).andE₁

#print axioms visible_monomial
#print axioms grid_basis
#print axioms power_column
#print axioms power_exchange

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
