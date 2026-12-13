import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksPowers

/-! Repeating the local generator preserves the annihilator and
the full charged Gram product. No separate test of the larger
polynomial evaluations is necessary. -/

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

theorem repeat_annihilator (F U r m : PTm n) (hr : Γ ⊢[PRAAx] le one r)
    (h : Γ ⊢[PRAAx] annihilator F U r m) :
    Γ ⊢[PRAAx] annihilator F (repeatMatrix U r) (r*r) m :=
  chain (flip (repeat_polynomial _ _ _ _ hr)) (chain (repeat_same hr h) (repeat_power _ _ _ hr))

theorem repeat_value (U H r m : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] same (repeatMatrix (value U H r m) r)
      (value (repeatMatrix U r) H (r*r) m) (r*r) (r*r) :=
  repeat_polynomial _ _ _ _ hr

theorem repeat_combine {A B X Y r : PTm n} (hr : Γ ⊢[PRAAx] le one r)
    (h : Γ ⊢[PRAAx] same (repeatMatrix A r) X (r*r) (r*r))
    (g : Γ ⊢[PRAAx] same (repeatMatrix B r) Y (r*r) (r*r)) :
    Γ ⊢[PRAAx] same (repeatMatrix (rightMap A B r r r) r)
      (rightMap X Y (r*r) (r*r) (r*r)) (r*r) (r*r) :=
  chain (repeat_product _ _ _ hr) (chain (post _ _ h) (pre _ _ g))

theorem repeat_adjusted (c U D G V r m u : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] same (repeatMatrix (adjusted c U D G V r m u) r)
      (adjusted c (repeatMatrix U r) D G V (r*r) m u) (r*r) (r*r) := by
  have g := chain (repeat_power (value U G r m) r u hr) (power_same (repeat_value _ _ _ _ hr) u)
  refine chain (repeat_scale _ _ _ hr) (matScale_congr (.eqRefl _) ?_)
  exact repeat_combine hr (repeat_combine hr (repeat_value _ _ _ _ hr) g) (repeat_value _ _ _ _ hr)

theorem adjusted_integral (p c U D G V r m u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] le one r)
    (h : Γ ⊢[PRAAx] matIntegral p (adjusted c U D G V r m u) r r) :
    Γ ⊢[PRAAx] matIntegral p (adjusted c (repeatMatrix U r) D G V (r*r) m u) (r*r) (r*r) :=
  SpreadCodedPAdicIntegrality.matDivisible_of_same (flip (repeat_adjusted _ _ _ _ _ _ _ _ hr))
    (repeat_integral _ _ _ hp hr h)

#print axioms repeat_annihilator
#print axioms repeat_value
#print axioms repeat_combine
#print axioms repeat_adjusted
#print axioms adjusted_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
