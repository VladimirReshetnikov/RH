import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRadicalColumns
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRadicalMultiplication
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.QuadraticProductRows

/-! # Integrality of a product column for a radical extension

Each reduction is modulo a monic polynomial with integer coefficients.
At most two such reductions are needed for a basis product. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open CyclotomicProgramTable (cyclotomicRow)
open CyclotomicRowsIntegerCompanion (integerRows subst_integerRows)
open RationalArithmetic (select_one select_zero)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalKroneckerProduct (kron_quo_lt)
open RationalMonicSplitProduct (productRemainder subst_productRemainder)
open TerminalVacuumQuadraticCyclotomicProduct (integer_remainder remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N P A d G H i k : PTm n}

theorem integer_product (hP : Γ ⊢[PRAAx] le one P)
    (g : Γ ⊢[PRAAx] integerRows G (phi P) zero) (h : Γ ⊢[PRAAx] integerRows H (phi P) zero) :
    Γ ⊢[PRAAx] integerRows (productRemainder (cyclotomicRow P) G H (phi P)) (phi P) zero := by
  have prod := integer_remainder G H hP g h
  unfold remainder at prod
  ipra_rw [CyclotomicExactDegree.cyclotomic_degree_phi P hP] at prod using
    [subst_integerRows,subst_productRemainder]
  exact prod

theorem integer_output (hP : Γ ⊢[PRAAx] le one P) (a : Γ ⊢[PRAAx] integerRows A (phi P) zero)
    (dim : Γ ⊢[PRAAx] d ≐ N * phi P) (hi : Γ ⊢[PRAAx] lt i d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] integerRect (output N P A d i k) d one := by
  have pos := Common.pos_of_one_le (AnalyticNumberTheory.Order.phi_positive hP)
  have hb := (div_mod_at (x := i) pos).andE₂
  have hc := (div_mod_at (x := k) pos).andE₂
  have prod := integer_product hP (integer_basis hb) (integer_basis hc)
  have hu := kron_quo_lt (lt_congr (.eqRefl i) dim hi)
  have hv := kron_quo_lt (lt_congr (.eqRefl k) dim hk)
  let t := quo i (phi P) + quo k (phi P)
  dsimp only [output]
  ipra_rcases lt_or_le t N as below | above with [hP,a,dim,prod,hu,hv]
  · ipra_rw [select_one _ _ _ (sg_lt below)] using [subst_integerRect]
    exact integer_intoBlock below dim prod
  · have bound := lt_of_lt_of_le (Order.add_lt_add_left _ hv) (add_le_add_right N (le_of_lt hu))
    have hs := Order.monus_lt_of_le_of_lt_add above bound
    ipra_rw [select_zero _ _ _ (sg_le above)] using [subst_integerRect]
    exact integer_intoBlock hs dim (integer_product hP a prod)

#print axioms integer_product
#print axioms integer_output

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
