import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.QuadraticProductRows
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicPowerAction
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalAffineValue

/-! # The two evaluated coefficients of a quadratic product

The constant and basis rows encode the product in the basis 1, B
with B² = −d. Evaluating the coefficients only requires the power
identities for the cyclotomic variable. No square root is needed here. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CyclotomicRowsIntegerCompanion (integerRows)
open RationalMonicSplitProduct (subst_productRemainder)
open TerminalVacuumQuadraticCyclotomicProduct (remainder integer_remainder)
open TerminalVacuumQuadraticProductRows (constantRows basisRows)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  {q D F R S W G H K L : PTm n}

theorem constant_value (F R S W d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (g : Γ ⊢[PRAAx] integerRows G (phi D) zero) (h : Γ ⊢[PRAAx] integerRows H (phi D) zero)
    (k : Γ ⊢[PRAAx] integerRows K (phi D) zero) (l : Γ ⊢[PRAAx] integerRows L (phi D) zero) :
    let E := rowValue q F R S W (phi D)
    Γ ⊢[PRAAx] E (constantRows D d G H K L) ≐
      coeffAdd q F (E (remainder D G K)) (coeffScale q F (pred q*d) (E (remainder D H L))) := by
  dsimp only
  ipra_rw [← CyclotomicExactDegree.cyclotomic_degree_phi D hD]
    using [subst_rowValue,subst_coeffAdd,subst_coeffScale]
  exact subtract_multiple_value _ _ _ _ d hq (integer_remainder _ _ hD g k) (integer_remainder _ _ hD h l)

theorem basis_value (F R S W : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (g : Γ ⊢[PRAAx] integerRows G (phi D) zero) (h : Γ ⊢[PRAAx] integerRows H (phi D) zero)
    (k : Γ ⊢[PRAAx] integerRows K (phi D) zero) (l : Γ ⊢[PRAAx] integerRows L (phi D) zero) :
    let E := rowValue q F R S W (phi D)
    Γ ⊢[PRAAx] E (basisRows D G H K L) ≐ coeffAdd q F (E (remainder D G L)) (E (remainder D H K)) := by
  dsimp only
  ipra_rw [← CyclotomicExactDegree.cyclotomic_degree_phi D hD] using [subst_rowValue,subst_coeffAdd]
  exact add_value _ _ _ _ hq (integer_remainder _ _ hD g l) (integer_remainder _ _ hD h k)

theorem remainder_value (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) (bound : Γ ⊢[PRAAx] le (phi D + phi D) D)
    (powers : Γ ⊢[PRAAx] readsPowers q F R S W D)
    (g : Γ ⊢[PRAAx] integerRows G (phi D) zero) (h : Γ ⊢[PRAAx] integerRows H (phi D) zero) :
    let E := rowValue q F R S W (phi D)
    Γ ⊢[PRAAx] E (remainder D G H) ≐ coeffMul q F R S (E G) (E H) := by
  dsimp only
  unfold remainder
  ipra_rw [CyclotomicExactDegree.cyclotomic_degree_phi D hD] using [subst_rowValue,subst_productRemainder]
  exact cyclotomic_product_value hq hF hR hD bound powers g h

theorem quadratic_product_values (d : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) (bound : Γ ⊢[PRAAx] le (phi D + phi D) D)
    (powers : Γ ⊢[PRAAx] readsPowers q F R S W D)
    (g : Γ ⊢[PRAAx] integerRows G (phi D) zero) (h : Γ ⊢[PRAAx] integerRows H (phi D) zero)
    (k : Γ ⊢[PRAAx] integerRows K (phi D) zero) (l : Γ ⊢[PRAAx] integerRows L (phi D) zero) :
    let E := rowValue q F R S W (phi D)
    Γ ⊢[PRAAx] E (constantRows D d G H K L) ≐ coeffAdd q F
        (coeffMul q F R S (E G) (E K)) (coeffScale q F (pred q*d) (coeffMul q F R S (E H) (E L))) ⋏
      E (basisRows D G H K L) ≐ coeffAdd q F
        (coeffMul q F R S (E G) (E L)) (coeffMul q F R S (E H) (E K)) := by
  have pos := le_trans Common.one_le_two hq
  have c := constant_value F R S W d pos hD g h k l
  have b := basis_value F R S W pos hD g h k l
  exact .andI
    (c.eqTrans (sum_congr _ _ (remainder_value hq hF hR hD bound powers g k)
      (scalar_right_congr _ _ _ (remainder_value hq hF hR hD bound powers h l))))
    (b.eqTrans (sum_congr _ _ (remainder_value hq hF hR hD bound powers g l)
      (remainder_value hq hF hR hD bound powers h k)))

#print axioms constant_value
#print axioms basis_value
#print axioms remainder_value
#print axioms quadratic_product_values

end LeanProofs.IPRA.Analysis.RationalMonicAction
