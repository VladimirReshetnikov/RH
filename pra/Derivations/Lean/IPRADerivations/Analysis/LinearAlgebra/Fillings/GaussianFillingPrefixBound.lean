import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingGroupedProduct
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRationalMonomial
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianMonomialNorm

/-! # Multinomial bounds on products of selected diagonal entries

Each group of columns contributes a prefix product. Its squared modulus
is the monomial of squared moduli. When the diagonal entries themselves
are nonnegative rationals, the estimate applies directly to their product. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.GaussianFillingOccupancy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.Occupancy (initial)
open LeanProofs.IPRA.Combinatorics.FactorialMajorization (factorials)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianFillingAction (operator diagonals operator_diagonal_entry)
open GaussianFiniteSumSquaredNorm (normBody)
open GaussianMonomial (norm_monomial monomial_of_embed)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalMetric (qnormSq)
open GaussianRationalProductWitness (qnormSq_congr)
open Products (fact)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalFiniteProduct (product product_well_formed)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (embed)
open RationalMonomialBound (powers)
open RationalNormalForm (normalize_fixed_point)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSignedInteger (natCode)
open TerminalFillingDiagramRows (diagramRowValid decodedFilling decoded_valid)
open TerminalFillingProductAction (fillingValid retainedFillingCount)
open TerminalRowRanks (selectedRowB)
open private selected_row_at from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowRanks

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D d N P i L W M x y : PTm n} {h g : PTm 2}

theorem operator_group_entry (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (a : Γ ⊢[PRAAx] assigned g d M y L W) :
    Γ ⊢[PRAAx] cell (operator D (diagonals D L d) d) i i ≐
      qprod (groupBody g) M (groupData D W (decodedFilling D d i) d y) :=
  (operator_diagonal_entry L hd hi).eqTrans (diagonal_by_group _ _ a)

theorem prefix_norm (L : PTm n) (valid : Γ ⊢[PRAAx] diagramRowValid D P d)
    (schedule : Γ ⊢[PRAAx] fits D d N h x) :
    Γ ⊢[PRAAx] qnormSq (prefixProduct h d L x P) ≐
      product (powers (normBody selectedRowB) (oB (incidence h))) N (pairT L (pairT d (pairT x P))) :=
  (qnormSq_congr (prefix_monomial L valid schedule)).eqTrans (norm_monomial _ _ _ _ _)

theorem prefix_embed (r : PTm 2) (valid : Γ ⊢[PRAAx] diagramRowValid D P d)
    (schedule : Γ ⊢[PRAAx] fits D d N h x)
    (entries : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift L) (var 0) ≐ embed (inst2 r (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] prefixProduct h d L x P ≐
      embed (product (powers r (oB (incidence h))) N (pairT y (pairT d (pairT x P)))) := by
  refine (prefix_monomial L valid schedule).eqTrans (monomial_of_embed _ _ _ _ _ _ _ ?_)
  ipra_enter [hj]
  rw [selected_row_at]
  exact entries.allOpen.wk.impE hj

theorem decoded_prefix_norm_le (L T : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) (schedule : Γ ⊢[PRAAx] fits D d N h x)
    (mass : Γ ⊢[PRAAx] rationalLE (sum (normBody selectedRowB) N L) T) :
    let E := ap2 (sumF h) d x
    let F := ap2 (prodF (factorials (oB (initial h)))) N (pairT d x)
    Γ ⊢[PRAAx] rationalLE
      (multiply (natCode (fact E)) (qnormSq (prefixProduct h d L x (decodedFilling D d i))))
      (multiply (natCode F) (power T E)) :=
  rationalLE_congr (multiply_congr (.eqRefl _) (prefix_norm L (decoded_valid _ _ _ hd) schedule).eqSymm)
    (.eqRefl _) (decoded_squared_monomial_le _ _ _ hd hi schedule mass)

theorem decoded_prefix_real_le (r : PTm 2) (T : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) (schedule : Γ ⊢[PRAAx] fits D d N h x)
    (entries : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift L) (var 0) ≐ embed (inst2 r (var 0) (Syn.shift y))))
    (rows : Γ ⊢[PRAAx] nonnegativeRows r N y) (mass : Γ ⊢[PRAAx] rationalLE (sum r N y) T) :
    let E := ap2 (sumF h) d x
    let F := ap2 (prodF (factorials (oB (initial h)))) N (pairT d x)
    Γ ⊢[PRAAx] rationalLE
      (multiply (natCode (fact E)) (fstT (prefixProduct h d L x (decodedFilling D d i))))
      (multiply (natCode F) (power T E)) := by
  have val := prefix_embed r (decoded_valid D d i hd) schedule entries
  have read := val.fstE.eqTrans (normalize_fixed_point _ (product_well_formed _ _ _))
  exact rationalLE_congr (multiply_congr (.eqRefl _) read.eqSymm) (.eqRefl _)
    (decoded_rational_monomial_le_of_mass r y T hd hi schedule rows mass)

#print axioms operator_group_entry
#print axioms prefix_norm
#print axioms prefix_embed
#print axioms decoded_prefix_norm_le
#print axioms decoded_prefix_real_le

end LeanProofs.IPRA.Analysis.GaussianFillingOccupancy
