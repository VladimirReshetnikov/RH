import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksAlgebra

/-! Matrix powers and matrix polynomial evaluation commute with
the block construction. The two inductions are over coded natural
indices in the object theory. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra (matId subst_matId matId_at matId_canonical same_refl rightMap_id_left)
open SpreadCodedPAdicIntegrality (matIntegral_matId qDivisible_qmul matDivisible_congr_exp)
open GaussianRationalHorner (qmul qadd qzero subst_qmul)
open GaussianRationalFiberVandermonde (delta delta_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalSyntheticDivision (qone qzero_canonical qone_canonical qmul_congr qmul_zero_left
  qmul_zero_right qadd_congr)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_one_right)
open SpreadNeighborKronecker (kron subst_kron outer inner)
open SpreadNeighborTraceReduction (tensor_product)
open SpreadCodedMatrixAlgebra (matAdd matAdd_at subst_matAdd matAdd_congr
  matScale matScale_at subst_matScale matScale_congr)
open GaussianRationalCoefficientScaling (qmul_add)
open TerminalLatticePolynomial (power subst_power power_succ power_zero power_canonical
  polynomial subst_polynomial accum subst_accum accum_zero accum_succ term subst_term
  value factors adjusted annihilator)
open GaussianPolynomialMultiplicationMatrix (slot)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalGaussianEmbedding (embed)
open TerminalLatticeKrylov (col transition)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_same {A B r : PTm n} (h : Γ ⊢[PRAAx] same A B r r) (j : PTm n) :
    Γ ⊢[PRAAx] same (power A r j) (power B r j) r r := by
  ipra_binduct_upto j using [subst_same,subst_power]
  · ipra_rw [power_zero,power_zero] using [subst_same]
    exact same_refl _ _ _
  · ipra_step [ih,_hj] with [h] using [subst_same,subst_power]
    ipra_rw [power_succ,power_succ] using [subst_same]
    exact chain (post _ _ h) (pre _ _ ih)

theorem repeat_power (U r j : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] same (repeatMatrix (power U r j) r)
      (power (repeatMatrix U r) (r*r) j) (r*r) (r*r) := by
  ipra_binduct_upto j using [subst_same,subst_power,subst_repeatMatrix]
  · ipra_rw [power_zero,power_zero] using [subst_same,subst_repeatMatrix]
    exact repeat_unit _ hr
  · ipra_step [ih,_hj] with [hr] using [subst_same,subst_power,subst_repeatMatrix]
    ipra_rw [power_succ,power_succ] using [subst_same,subst_repeatMatrix]
    exact chain (repeat_product _ _ _ hr) (pre _ _ ih)

theorem repeat_term (U B r m j : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] same (repeatMatrix (term U B r m j) r)
      (term (repeatMatrix U r) B (r*r) m j) (r*r) (r*r) :=
  chain (repeat_scale _ _ _ hr) (matScale_congr (.eqRefl _) (repeat_power _ _ _ hr))

theorem repeat_polynomial (U B r m : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] same (repeatMatrix (polynomial U B r m) r)
      (polynomial (repeatMatrix U r) B (r*r) m) (r*r) (r*r) := by
  suffices ∀ j, Γ ⊢[PRAAx] same (repeatMatrix (accum U B r m j) r)
      (accum (repeatMatrix U r) B (r*r) m j) (r*r) (r*r) from this m
  intro j
  ipra_binduct_upto j using [subst_same,subst_accum,subst_repeatMatrix]
  · ipra_rw [accum_zero,accum_zero] using [subst_same,subst_repeatMatrix]
    exact chain (repeat_scale _ _ _ hr) (matScale_congr (.eqRefl _) (repeat_unit _ hr))
  · ipra_step [ih,_hj] with [hr] using [subst_same,subst_accum,subst_repeatMatrix]
    ipra_rw [accum_succ,accum_succ] using [subst_same,subst_repeatMatrix]
    exact chain (repeat_add _ _ _ hr) (matAdd_congr ih (repeat_term _ _ _ _ _ hr))

#print axioms power_same
#print axioms repeat_power
#print axioms repeat_term
#print axioms repeat_polynomial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
